import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

/-!
# Short rank-five words and rank-six letters in synchronizing automata

A rank at most six letter suffices for the quadratic reset bound in
every dimension at least 26. At 25 states, a word of rank at most five
and length at most 20 suffices in the presence of such a letter. More
generally, a short low-rank entrance and any reserve of quickly merged
pairs can be combined; the entrance need not be an original letter.
H1 retains small low-rank machines and H2 retains minimum rank at least
seven, in both cases only after these concrete certificates fail.

Credit: @wzcxykcywl233. Pin's compression estimate is from J.-E. Pin,
Utilisation de l'algebre lineaire en theorie des automates, Proposition 5.
The Lean short_fiber_collision, pin_image_compression and short_exit
proofs are from @neiam00 (PR #174417, blob 5e012862d21595e1af91e860c1cd88121f83e321).
The rank-four prefix, pair-pool finish and disjoint-fiber count build on
@wzcxykcywl233's PR #177597; repeated here with credit so the only
project import is the merged parent. Reused source is Apache-2.0.
-/


namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R4

/-- A short word makes the composite from a set of representatives to the fibers
of a surjection noninjective. The representatives may be any states. -/
theorem short_fiber_collision {α Q : Type*} [Fintype Q] {I : Type*} [Fintype I] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → I) (hf : Function.Surjective f) (e : I → Q) (hi : 2 ≤ Fintype.card I) :
    ∃ v : List α, v.length ≤ Fintype.card Q - Fintype.card I + 1 ∧
      ¬ Function.Injective (fun i => f (M.evalFrom (e i) v)) := by
  classical
  let Z : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i : I, LinearMap.proj i
  have Z_apply (g : I → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : I, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let lift : Z.ker →ₗ[ℚ] (Q → ℚ) := (LinearMap.funLeft ℚ ℚ f).comp Z.ker.subtype
  let orbit (v : List α) (g : Z.ker) : Q → ℚ := fun q => g.val (f (M.evalFrom q v))
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : Z.ker), w.length ≤ k ∧ x = orbit w g}
  have gen (w : List α) (g : Z.ker) {k} (hw : w.length ≤ k) : orbit w g ∈ V k :=
    Submodule.subset_span ⟨w, g, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, g, hl, rfl⟩
    exact ⟨w, g, hl.trans h, rfl⟩
  have lift_inj : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f hf).comp Subtype.val_injective
  have lift_le : LinearMap.range lift ≤ V 0 := by
    rintro _ ⟨g, rfl⟩
    exact gen [] g le_rfl
  have dim0 : Fintype.card I ≤ Module.finrank ℚ (V 0) + 1 := by
    have h1 := Submodule.finrank_mono lift_le
    rw [LinearMap.finrank_range_of_inj lift_inj] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Z
    rw [Module.finrank_pi] at h2
    have h3 := Submodule.finrank_le (LinearMap.range Z)
    rw [Module.finrank_self] at h3
    omega
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
    omega
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let s := f z
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  let g₀ : I → ℚ := fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0)
  have hg₀ : g₀ ∈ Z.ker := by
    rw [LinearMap.mem_ker, Z_apply]
    simp [g₀, Finset.sum_sub_distrib]
  have escape : orbit r ⟨g₀, hg₀⟩ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit, hz, g₀, s, Ne.symm ht] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r _ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, g, hl, rfl⟩
        exact gen (a :: w) g (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) (g : Z.ker) : orbit w g ∈ V j := by
      induction w with
      | nil => exact gen [] g (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r _))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card I + j ≤ Module.finrank ℚ (V j) + 1 := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q - Fintype.card I + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (g : Z.ker), w.length ≤ d ∧ orbit w g ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, g, hl, rfl⟩
    exact h w g hl
  obtain ⟨w, g, hw, hbad⟩ := witness
  refine ⟨w, hw.trans dlen, fun hinj => hbad ((memH _).mpr ?_)⟩
  let p : I ≃ I := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  calc
    ∑ i, orbit w g (e i) = ∑ i, g.val (p i) := rfl
    _ = ∑ i, g.val i := p.sum_comp _
    _ = 0 := (Z_apply _).symm.trans g.property

/-- Pin's 1978 compression estimate. A word reaching k states can be replaced by
a lower-rank word whose length is at most twice its length plus n - k + 1. -/
theorem pin_image_compression {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) :
    ∃ w : List α, (Finset.univ.image (fun q => M.evalFrom q w)).card < (Finset.univ.image (fun q => M.evalFrom q u)).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card) + 1 := by
  classical
  let R := Finset.univ.image (fun q => M.evalFrom q u)
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa only [Fintype.card_coe, R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : Finset.univ.image (fun q => M.evalFrom q (u ++ v ++ u)) = R.image step := by
    ext q
    simp [R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_⟩
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card + 1 at hv
    omega

theorem sync_of_one {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) {w : List α}
    (h : (Finset.univ.image (fun q => M.evalFrom q w)).card ≤ 1) : M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨M.start, Finset.mem_univ _, rfl⟩

/-- A rank-four word of length t reaches rank two within 4t+3n−8 letters. -/
theorem rank_two_prefix {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4) :
    ∃ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 2 ∧
      v.length ≤ 4 * u.length + 3 * Fintype.card Q - 8 := by
  have step : ∃ z : List α, (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 3 ∧
      z.length ≤ 2 * u.length + Fintype.card Q - 3 := by
    by_cases h : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 3
    · exact ⟨u, h, by omega⟩
    obtain ⟨z, hz, hl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨z, by omega, by omega⟩
  obtain ⟨z, hz, hl⟩ := step
  by_cases h : (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 2
  · exact ⟨z, h, by omega⟩
  obtain ⟨v, hv, hlv⟩ := pin_image_compression M hs z (by omega)
  exact ⟨v, by omega, by omega⟩

theorem short_exit {α : Type*} {S : Type*} (A : DFA α S) (x : S) (D : Finset S)
    (hex : ∃ w : List α, A.evalFrom x w ∉ D) :
    ∃ w : List α, A.evalFrom x w ∉ D ∧ w.length ≤ D.card := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ A.evalFrom x w ∉ D
  have ex : ∃ k, P k := by
    obtain ⟨w, h⟩ := hex
    exact ⟨_, w, rfl, h⟩
  obtain ⟨w, hl, hout⟩ := Nat.find_spec ex
  have shortest (u : List α) (hu : A.evalFrom x u ∉ D) : w.length ≤ u.length :=
    hl ▸ Nat.find_min' ex ⟨u, rfl, hu⟩
  let s (i : ℕ) := A.evalFrom x (w.take i)
  have inside (i : ℕ) (hi : i < w.length) : s i ∈ D := by
    by_contra h
    have h' := shortest (w.take i) h
    simp [List.length_take, min_eq_left hi.le] at h'
    omega
  have different {i j : ℕ} (hij : i < j) (hj : j < w.length) : s i ≠ s j := by
    intro eq
    have hu : A.evalFrom x (w.take i ++ w.drop j) ∉ D := by
      rw [DFA.evalFrom_of_append, show A.evalFrom x (w.take i) = A.evalFrom x (w.take j) from eq,
        ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hout
    have h' := shortest _ hu
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at h'
    omega
  have inj : Set.InjOn s ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (different h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (different h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn s
    (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  exact ⟨w, hout, by simpa using count⟩

/-- The last pair is reached after a rank-four entrance. Credit for the
finite shortest-exit argument used below belongs to @neiam00, PR #174417. -/

theorem pair_pool_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d := by
  classical
  obtain ⟨v,hv,hl⟩ := rank_two_prefix M hs hn u hu
  let S := Finset.univ.image (fun q => M.evalFrom q v)
  let A : DFA α (Finset Q) := { step := fun X a => X.image (fun q => M.step q a), start := S, accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image (fun q => M.evalFrom q w) := by
    induction w generalizing X with
    | nil => simp
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  let D := Finset.univ.powersetCard 2 \ P
  obtain ⟨r,z,hr⟩ := hs
  have blanket : (A.evalFrom S r).card ≤ 1 := by
    rw [eval]
    apply Finset.card_le_one.mpr
    rintro _ hx _ hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hr x).trans (hr y).symm
  have out : A.evalFrom S r ∉ D := by
    intro h
    have c := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    omega
  obtain ⟨t,ht,tl⟩ := short_exit A S D ⟨r,out⟩
  let X := A.evalFrom S t
  have xle : X.card ≤ 2 := by
    change (A.evalFrom S t).card ≤ 2
    rw [eval]; exact Finset.card_image_le.trans hv
  have last : ∃ l : List α, l.length ≤ d ∧ (A.evalFrom X l).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact ⟨[], by simp, h⟩
    have exactTwo : X.card = 2 := by omega
    have hp : X ∈ P := by
      by_contra h'
      apply ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, exactTwo⟩, h'⟩
    obtain ⟨l,hl,hx⟩ := fast _ hp
    exact ⟨l,hl,by rw [eval]; exact hx⟩
  obtain ⟨l,ll,lx⟩ := last
  have finalImg : Finset.univ.image (fun q => M.evalFrom q (v ++ t ++ l)) = A.evalFrom X l := by
    simp [X, S, eval, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨v ++ t ++ l, sync_of_one M (finalImg ▸ lx), ?_⟩
  change t.length ≤ (Finset.univ.powersetCard 2 \ P).card at tl
  rw [Finset.card_sdiff_of_subset hP, Finset.card_powersetCard, Finset.card_univ] at tl
  simp only [List.length_append]; omega

private theorem four_per_state (b : ℕ) : 4 * b ≤ b.choose 2 + 10 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2 = b.choose 1 + b.choose 2 from Nat.choose_succ_succ b 1,
      Nat.choose_one_right]
    by_cases small : b < 4
    · interval_cases b <;> decide
    · omega


/-- Four times the number of states, less ten per image state, is a
lower bound for the number of pairs merged by the original letter. -/
theorem letter_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P ⊆ Finset.univ.powersetCard 2 ∧
      4 * Fintype.card Q ≤ P.card + 10 * (Finset.univ.image (fun q => M.step q a)).card ∧
      ∀ U ∈ P, ∃ t : List α, t.length ≤ 1 ∧ (U.image (fun q => M.evalFrom q t)).card ≤ 1 := by
  classical
  let f := fun q => M.step q a
  let R := Finset.univ.image f
  let B := fun i => Finset.univ.filter (fun q => f q = i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi, hn⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨hj, _⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
    exact hij ((Finset.mem_filter.mp (hi hx)).2.symm.trans (Finset.mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R, (B i).card) = Fintype.card Q := by
    apply Eq.trans (Finset.sum_card_fiberwise_eq_card_filter Finset.univ R f)
    have he : Finset.univ.filter (fun i => f i ∈ R) = Finset.univ := by
      ext x
      simp [R]
    rw [he, Finset.card_univ]
  have pool : P.card = ∑ i ∈ R, (B i).card.choose 2 := by
    change (R.biUnion C).card = _
    rw [Finset.card_biUnion dis]
    simp only [C, Finset.card_powersetCard]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hi).2⟩
  · change 4 * Fintype.card Q ≤ P.card + 10 * R.card
    have bound := Finset.sum_le_sum (s := R) (fun i _ => four_per_state (B i).card)
    simpa [← Finset.mul_sum, count, Finset.sum_add_distrib, ← pool, Nat.mul_comm R.card 10] using bound
  · intro U hU
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
    have sub := (Finset.mem_powersetCard.mp hi).1
    refine ⟨[a], by simp, Finset.card_le_one.mpr ?_⟩
    rintro _ hx _ hy
    obtain ⟨x,hxU,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyU,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (sub hxU)).2.trans (Finset.mem_filter.mp (sub hyU)).2.symm


/-- Continue from any original word of rank at most five, retaining the actual
cost of that word and any verified set of quickly merged state pairs. -/
theorem entrance_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 7 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤
      (if (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 then
        4*u.length + 3*Fintype.card Q - 8 else 8*u.length + 7*Fintype.card Q - 24) +
        ((Fintype.card Q).choose 2 - P.card) + d := by
  by_cases low : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4
  · rw [if_pos low]
    exact pair_pool_reset M hs (by omega) u low P d hP fast
  · rw [if_neg low]
    obtain ⟨v,hv,hl⟩ := pin_image_compression M hs u (by omega)
    obtain ⟨w,hw,bl⟩ := pair_pool_reset M hs (by omega) v (by omega) P d hP fast
    exact ⟨w,hw,by omega⟩

/-- An original rank-six letter reaches rank at most five within n-3 steps. -/
theorem six_to_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 7 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 6) :
    ∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5 ∧
      u.length ≤ Fintype.card Q - 3 := by
  change (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 6 at ha
  by_cases small : (Finset.univ.image (fun q => M.evalFrom q [a])).card ≤ 5
  · exact ⟨[a],small,by simp; omega⟩
  · obtain ⟨u,hu,hl⟩ := pin_image_compression M hs [a] (by omega)
    simp only [List.length_singleton] at hl
    exact ⟨u,by omega,by omega⟩

/-- Explicit bound using the kernel of the original letter, even if the
rank-five entrance was found by a different word. -/
theorem six_entrance_cost {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 7 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 6) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (8*u.length + 7*Fintype.card Q - 24) +
        ((Fintype.card Q).choose 2 - (4*Fintype.card Q - 60)) + 1 := by
  obtain ⟨P,hP,count,fast⟩ := letter_pool M a
  obtain ⟨w,hw,hl⟩ := entrance_reset M hs hn u hu P 1 hP fast
  refine ⟨w,hw,?_⟩
  split at hl <;> omega

/-- The quadratic bound for every synchronizing DFA of size at least 26
with a letter of rank at most six. Connectivity is unnecessary. -/
theorem rank_six_of_twenty_six {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 26 ≤ Fintype.card Q) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  obtain ⟨u,hu,hlen⟩ := six_to_five M hs (by omega) a ha
  obtain ⟨w,hw,hl⟩ := six_entrance_cost M hs (by omega) a ha u hu
  refine ⟨w,hw,hl.trans ?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk] at hlen ⊢
  rw [Nat.choose_two_right]
  have pred : 26+k-1 = k+25 := by omega
  rw [pred]
  have prod : (26+k)*(k+25) = k*k+51*k+650 := by ring
  have sq : (k+25)^2 = k*k+50*k+625 := by ring
  rw [prod,sq]
  omega

/-- For n=25 a rank-five word of length at most 20 already gives 572
steps. In particular this covers a sandwich f u f with |u| at most 18. -/
theorem twenty_five_short_entrance {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : Fintype.card Q = 25) (a : α)
    (ha : (Finset.univ.image (fun q => M.step q a)).card ≤ 6) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5) (ht : u.length ≤ 20) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 572 := by
  obtain ⟨w,hw,hl⟩ := six_entrance_cost M hs (by omega) a ha u hu
  rw [hn] at hl
  have pairs : (25 : ℕ).choose 2 = 300 := by decide
  rw [pairs] at hl
  exact ⟨w,hw,by omega⟩

/-- At 25 states a reserve of d+43 (respectively d+51) pairs mergeable
in d original letters pays for a rank-five entrance of length 21 (22). -/
theorem twenty_five_pair_reserve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : Fintype.card Q = 25) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1)
    (budget : (u.length ≤ 21 ∧ d+43 ≤ P.card) ∨ (u.length ≤ 22 ∧ d+51 ≤ P.card)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 576 := by
  obtain ⟨w,hw,hl⟩ := entrance_reset M hs (by omega) u hu P d hP fast
  have cardle := Finset.card_le_card hP
  rw [Finset.card_powersetCard, Finset.card_univ, hn] at cardle
  rw [hn] at hl
  have pairs : (25 : ℕ).choose 2 = 300 := by decide
  rw [pairs] at hl cardle
  refine ⟨w,hw,?_⟩
  split at hl <;> rcases budget with b|b <;> omega


def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∃ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 6) → Fintype.card Q ≤ 25 →
    (Fintype.card Q = 25 → ∀ u : List α, u.length ≤ 20 →
      6 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (if (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 then
        4*u.length + 3*Fintype.card Q - 8 else 8*u.length + 7*Fintype.card Q - 24) +
        ((Fintype.card Q).choose 2 - P.card) + d ≤ (Fintype.card Q - 1)^2) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ a : α, 7 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (if (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 then
        4*u.length + 3*Fintype.card Q - 8 else 8*u.length + 7*Fintype.card Q - 24) +
        ((Fintype.card Q).choose 2 - P.card) + d ≤ (Fintype.card Q - 1)^2) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H2 := by
  intro hlow hhigh α Q _ M hn hs reach hard norank3
  classical
  by_cases noCert : ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (if (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 then
        4*u.length + 3*Fintype.card Q - 8 else 8*u.length + 7*Fintype.card Q - 24) +
        ((Fintype.card Q).choose 2 - P.card) + d ≤ (Fintype.card Q - 1)^2)
  · by_cases low : ∃ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 6
    · by_cases large : 26 ≤ Fintype.card Q
      · obtain ⟨a,ha⟩ := low
        exact rank_six_of_twenty_six M hs large a ha
      · by_cases short : Fintype.card Q = 25 ∧ ∃ u : List α, u.length ≤ 20 ∧
            (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5
        · obtain ⟨hn25,u,ht,hu⟩ := short
          obtain ⟨a,ha⟩ := low
          obtain ⟨w,hw,hl⟩ := twenty_five_short_entrance M hs hn25 a ha u hu ht
          exact ⟨w,hw,by rw [hn25]; omega⟩
        · apply hlow M hn hs reach hard norank3 low (by omega) _ noCert
          intro hn25 u ht
          by_contra! hu
          exact short ⟨hn25,u,ht,by omega⟩
    · apply hhigh M hn hs reach hard norank3 _ noCert
      intro a
      by_contra! ha
      exact low ⟨a,by omega⟩
  · obtain ⟨u,P,d,hu,hP,fast,bound⟩ := Classical.not_not.mp noCert
    obtain ⟨w,hw,hl⟩ := entrance_reset M hs hn u hu P d hP fast
    exact ⟨w,hw,hl.trans bound⟩


end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R4
