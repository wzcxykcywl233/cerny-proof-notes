import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1

/-!
# Short rank-five words and rank-six letters in synchronizing automata

For the strongly connected parent, an original letter of rank at most six
suffices from 23 states. Weighted short returns give 475, 515 and 566
steps in sizes 23, 24 and 25. From 29 states a word of rank at most five
and length at most the size also suffices for any synchronizing automaton.
For any rank-five entrance of length t the additional bound is
9t + 7n - 24 plus the maximum number of cross-fiber pairs of a five-part
partition of n. At n = 100, a word of length at most 569 suffices.
H1 keeps sizes at most 22. H2 keeps the remaining high-rank machines.
The original pair certificates and their independent lemmas are retained.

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


theorem short_ball {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (S D : Finset Q) (hS : S.Nonempty) (hD : D ≠ Finset.univ) (k : ℕ)
    (inside : ∀ x ∈ S, ∀ w : List α, w.length ≤ k → M.evalFrom x w ∈ D) :
    S.card + k ≤ D.card := by
  classical
  let ball (j : ℕ) := Finset.univ.filter (fun y => ∃ x ∈ S, ∃ w : List α,
    w.length ≤ j ∧ M.evalFrom x w = y)
  have start (j : ℕ) : S ⊆ ball j := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, [], by simp, rfl⟩
  have mono (j : ℕ) : ball j ⊆ ball (j+1) := by
    intro y hy
    obtain ⟨x, hx, w, hw, he⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w, by omega, he⟩
  have next (j : ℕ) (hj : j < k) : (ball j).card < (ball (j+1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨mono j, ?_⟩
    intro eq
    have closed (y) (hy : y ∈ ball j) (a : α) : M.step y a ∈ ball j := by
      obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
      rw [eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w ++ [a],
        by simp; omega, by simp [DFA.evalFrom_of_append, he]⟩
    have allwords (w : List α) (x) (hx : x ∈ ball j) : M.evalFrom x w ∈ ball j := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (closed _ hx a)
    apply hD
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := hS
    obtain ⟨w,he⟩ := reach x y
    have hy := allwords w x (start j hx)
    rw [he] at hy
    obtain ⟨b,hb,v,hv,ev⟩ := (Finset.mem_filter.mp hy).2
    exact ev ▸ inside b hb v (by omega)
  have grow (j : ℕ) (hj : j ≤ k) : S.card+j ≤ (ball j).card := by
    induction j with
    | zero => simpa using Finset.card_le_card (start 0)
    | succ j ih =>
      have h := ih (show j ≤ k by omega)
      have h' := next j (by omega)
      omega
  have sub : ball k ⊆ D := by
    intro y hy
    obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
    exact he ▸ inside x hx w hw
  exact (grow k le_rfl).trans (Finset.card_le_card sub)

/-- If all short returns preserve both sides of a nontrivial cut of the
image, their disjoint fiber pools require at least |A|+|B|+2k states. -/
theorem short_return_cut {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (a : α) (A B : Finset Q) (hA : A.Nonempty) (hB : B.Nonempty) (dis : Disjoint A B)
    (k : ℕ) (left : ∀ x ∈ A, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ A)
    (right : ∀ x ∈ B, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ B) :
    A.card+B.card+2*k ≤ Fintype.card Q := by
  classical
  let U := Finset.univ.filter (fun x => M.step x a ∈ A)
  let V := Finset.univ.filter (fun x => M.step x a ∈ B)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  have hu : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hx [] (by simp)⟩
  have hv : y ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hy [] (by simp)⟩
  have uProper : U ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV (eq ▸ Finset.mem_univ y) hv
  have vProper : V ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV hu (eq ▸ Finset.mem_univ x)
  have l := short_ball M reach A U ⟨x,hx⟩ uProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hq w hw⟩)
  have r := short_ball M reach B V ⟨y,hy⟩ vProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hq w hw⟩)
  have total : U.card + V.card ≤ Fintype.card Q := by
    rw [← Finset.card_union_of_disjoint hUV]
    exact Finset.card_le_univ _
  omega

/- Pin compression from a rank-six original letter and an affine lower bound
on the number of pairs in its fibers. Every bound counts original letters. -/
namespace RankSixBalance
open Finset

theorem fiber_four (b : ℕ) : 4*b ≤ b.choose 2+10 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<4
    · interval_cases b <;> decide
    · omega

/-- A single original letter of rank c merges a pool P with 4n ≤ |P|+10c. -/
theorem kernel_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      4*Fintype.card Q ≤ P.card + 10*(univ.image (fun q => M.step q a)).card ∧
      ∀ S ∈ P, (S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let f := fun q => M.step q a
  let R := univ.image f
  let B := fun i => univ.filter (fun q => f q=i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    exact hij ((mem_filter.mp (hi hx)).2.symm.trans (mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R,(B i).card)=Fintype.card Q := by
    apply Eq.trans (sum_card_fiberwise_eq_card_filter univ R f)
    have e : univ.filter (fun i => f i∈R)=univ := by ext x;simp [R]
    rw [e,card_univ]
  have pool : P.card=∑ i ∈ R,(B i).card.choose 2 := by
    change (R.biUnion C).card=_
    rw [card_biUnion dis]
    simp only [C,card_powersetCard]
  refine ⟨P,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change 4*Fintype.card Q≤P.card+10*R.card
    have h := sum_le_sum (s:=R) (fun i _ => fiber_four (B i).card)
    simpa [← Finset.mul_sum,count,Finset.sum_add_distrib,← pool,Nat.mul_comm R.card 10] using h
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2.trans
      (mem_filter.mp ((mem_powersetCard.mp hi).1 hb)).2.symm

/-- Reuse a genuine rank-five entrance when a short one has already been found. -/
theorem four_of_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ u : List α, (univ.image (fun q => M.evalFrom q u)).card≤4 ∧
      u.length≤2*v.length+Fintype.card Q-4 := by
  by_cases h : (univ.image (fun q => M.evalFrom q v)).card≤4
  · exact ⟨v,h,by omega⟩
  obtain ⟨u,rank,len⟩ := pin_image_compression M hs v (by omega)
  exact ⟨u,by omega,by omega⟩

theorem five_of_six {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) :
    ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤5 ∧
      v.length≤Fintype.card Q-3 := by
  change (univ.image (fun q => M.evalFrom q [a])).card≤6 at ha
  by_cases h : (univ.image (fun q => M.evalFrom q [a])).card≤5
  · exact ⟨[a],h,by simp;omega⟩
  obtain ⟨v,rank,len⟩ := pin_image_compression M hs [a] (by omega)
  simp only [List.length_singleton] at len
  exact ⟨v,by omega,by omega⟩

theorem finish_from_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤8*v.length+7*Fintype.card Q-24 +
          ((Fintype.card Q).choose 2-(4*Fintype.card Q-60))+1 := by
  obtain ⟨u,hu,ul⟩ := four_of_five M hs hn v hv
  obtain ⟨P,hP,sz,fast⟩ := kernel_pool M a
  obtain ⟨w,hw,len⟩ := pair_pool_reset M hs (by omega) u hu P 1 hP
    (fun S h => ⟨[a],by simp,fast S h⟩)
  exact ⟨w,hw,by omega⟩

theorem coarse {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q).choose 2+11*Fintype.card Q+13 := by
  obtain ⟨v,hv,vl⟩ := five_of_six M hs hn a ha
  obtain ⟨w,hw,len⟩ := finish_from_five M hs hn a ha v hv
  have enough : 4*Fintype.card Q-60≤(Fintype.card Q).choose 2 := by
    obtain ⟨P,sub,sz,_⟩ := kernel_pool M a
    have ub := card_le_card sub
    rw [card_powersetCard,card_univ] at ub
    omega
  exact ⟨w,hw,by omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card≤6)
    (hn : 26≤Fintype.card Q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,len⟩ := coarse M hs (by omega) a ha
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj] at len ⊢
  have sub : 26+j-1=j+25 := by omega
  rw [Nat.choose_two_right,sub] at len
  rw [sub]
  have prod : (26+j)*(j+25)=j*j+51*j+650 := by ring
  have sq : (j+25)^2=j*j+50*j+625 := by ring
  rw [prod] at len
  rw [sq]
  exact ⟨w,hw,by omega⟩

end RankSixBalance

/- A word of rank at most five and length at most the number of states
suffices for the square bound on every synchronizing table with n≥29.
A one-letter auxiliary table is used only to count the kernel of the word.
Every selected pair is paid for by that entire original word. -/
namespace ShortRankFiveWord
open Finset

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤(Fintype.card Q).choose 2+9*v.length+3*Fintype.card Q+26 := by
  let K : DFA Unit Q := { start := M.start, accept := Set.univ, step := fun q _ => M.evalFrom q v }
  obtain ⟨P,sub,size,quick⟩ := RankSixBalance.kernel_pool K ()
  change 4*Fintype.card Q≤P.card+10*(univ.image (fun q => M.evalFrom q v)).card at size
  obtain ⟨u,hu,ul⟩ := RankSixBalance.four_of_five M hs hn v rank
  obtain ⟨w,hw,wl⟩ := pair_pool_reset M hs (by omega) u hu P v.length sub
    (fun S h => ⟨v,le_rfl,quick S h⟩)
  have cap := card_le_card sub
  rw [card_powersetCard,card_univ] at cap
  exact ⟨w,hw,by omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (short : v.length≤Fintype.card Q) (hn : 29≤Fintype.card Q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩ := bound M hs (by omega) v rank
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le hn
  rw [eq] at b short ⊢
  have s : 29+j-1=j+28 := by omega
  rw [Nat.choose_two_right,s] at b
  rw [s]
  have prod : (29+j)*(j+28)=j*j+57*j+812 := by ring
  have sq : (j+28)^2=j*j+56*j+784 := by ring
  rw [prod] at b;rw [sq]
  exact ⟨w,hw,by omega⟩

end ShortRankFiveWord

/- Complete a genuine rank-three prefix with one Pin sandwich and the
physical one-letter kernel pool. -/
namespace SixPairTail
open Finset

theorem finish {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤6) (u : List α)
    (three : (univ.image (fun q => M.evalFrom q u)).card≤3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤2*u.length+Fintype.card Q-2+((Fintype.card Q).choose 2-(4*Fintype.card Q-60))+1 := by
  classical
  obtain ⟨v,two,len⟩ : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤2 ∧
      v.length≤2*u.length+Fintype.card Q-2 := by
    by_cases small : (univ.image (fun q => M.evalFrom q u)).card≤2
    · exact ⟨u,small,by omega⟩
    obtain ⟨v,l,vl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v,by omega,by omega⟩
  obtain ⟨P,sub,sz,cheap⟩ := RankSixBalance.kernel_pool M a
  let E := univ.powersetCard 2 \ P
  have covers (x y : Q) (ne : M.step x a ≠ M.step y a) : {x,y}∈E := by
    have xy : x≠y := fun h => ne (congrArg (fun i => M.step i a) h)
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy⟩,?_⟩
    intro h
    have low := cheap _ h
    apply ne
    exact card_le_one.mp low _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : x∈({x,y}:Finset Q)))
      _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : y∈({x,y}:Finset Q)))
  have cap : E.card≤(Fintype.card Q).choose 2-(4*Fintype.card Q-60) := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
    omega
  let S := univ.image (fun q => M.evalFrom q v)
  by_cases one : S.card≤1
  · exact ⟨v,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q v ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

end SixPairTail

open Finset MulAction
/- Repeated short returns on six representatives pay for 23, 24 and 25 states.
The weighted argument counts lengths in the original alphabet. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem short_returns_small {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (Finset.univ.image (fun q => M.step q a)).card ≤ 6)
    (n : Fintype.card Q = 23 ∨ Fintype.card Q = 24 ∨ Fintype.card Q = 25)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (if Fintype.card Q = 23 then 475 else if Fintype.card Q = 24 then 515 else 566) := by
  classical
  -- SixReturnMotion
  let generator {α Q : Type} (M : DFA α Q) (e : (Fin 6) → Q) (c : Q → (Fin 6)) (k : ℕ) : Set (Equiv.Perm (Fin 6)) :=
    {p | ∃ s : List α, s.length≤k ∧ ∀ i, c (M.evalFrom (e i) s)=p i}

  have full_orbit {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
      (a : α) (e : (Fin 6) → Q) (c : Q → (Fin 6)) (einj : Function.Injective e) (entry : ∀ q, M.step q a=e (c q))
      (k : ℕ) (size : Fintype.card Q<6+2*k)
      (perm : ∀ s : List α, s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
      (x : (Fin 6)) : orbit (Subgroup.closure (generator M e c k)) x=Set.univ := by
    classical
    let A := generator M e c k
    let H := Subgroup.closure A
    let row (s : List α) (i : (Fin 6)) := c (M.evalFrom (e i) s)
    have same (s : List α) (sl : s.length≤k) (i : (Fin 6)) : row s i∈orbit H x ↔ i∈orbit H x := by
      let a := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (perm s sl))
      have ha : a ∈ A := ⟨s,sl,fun _ => rfl⟩
      let g : H := ⟨a,Subgroup.subset_closure ha⟩
      change g • i ∈ orbit H x ↔ i∈orbit H x
      rw [←orbit_eq_iff,←orbit_eq_iff,orbit_smul]
    by_contra proper
    let X := (orbit H x).toFinset
    have mem (i : (Fin 6)) : i∈X ↔ i∈orbit H x := Set.mem_toFinset
    have ne : X.Nonempty := ⟨x,(mem x).mpr (mem_orbit_self _)⟩
    have ne' : Xᶜ.Nonempty := by
      obtain ⟨i,h⟩ : ∃ i : (Fin 6), i∉orbit H x := by by_contra! all;exact proper (Set.eq_univ_of_forall all)
      exact ⟨i,mem_compl.mpr (fun hi => h ((mem _).mp hi))⟩
    have dis : Disjoint (X.image e) (Xᶜ.image e) := by
      apply disjoint_left.mpr
      intro q hl hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
      obtain ⟨j,hj,h⟩ := mem_image.mp hr
      exact (mem_compl.mp hj) ((einj h).symm ▸ hi)
    have bound := short_return_cut M reach a (X.image e) (Xᶜ.image e) (ne.image _) (ne'.image _) dis k
      (by
        intro q hq w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        rw [entry]
        exact mem_image.mpr ⟨row w i,(mem _).mpr ((same w hw i).mpr ((mem _).mp hi)),rfl⟩)
      (by
        intro q hq w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        rw [entry]
        exact mem_image.mpr ⟨row w i,mem_compl.mpr (fun h => mem_compl.mp hi
          ((mem i).mpr ((same w hw i).mp ((mem _).mp h)))),rfl⟩)
    rw [card_image_of_injective _ einj,card_image_of_injective _ einj,card_compl,Fintype.card_fin] at bound
    have le : X.card≤6 := by simpa using X.card_le_univ
    omega

  let action (A : Set (Equiv.Perm (Fin 6))) : DFA A (Fin 6) :=
    { start := 0,
      step := fun i p => p.val i,
      accept := Set.univ }

  have positive (A : Set (Equiv.Perm (Fin 6))) (g : Subgroup.closure A) :
      ∃ w : List A, ∀ i, (action A).evalFrom i w=g.val i := by
    have member : g.val∈Submonoid.closure A := by rw [←Subgroup.closure_toSubmonoid_of_finite];exact g.property
    generalize he : g.val=b at member ⊢
    clear he g
    induction member using Submonoid.closure_induction with
    | mem a ha => exact ⟨[⟨a,ha⟩],fun _ => rfl⟩
    | one => exact ⟨[],fun _ => rfl⟩
    | mul a b _ _ ia ib =>
      obtain ⟨s,hs⟩ := ia
      obtain ⟨t,ht⟩ := ib
      exact ⟨t++s,fun _ => by rw [DFA.evalFrom_of_append,ht,hs];rfl⟩

  have eval_perm (A : Set (Equiv.Perm (Fin 6))) (w : List A) : ∃ p : (Equiv.Perm (Fin 6)), ∀ i, (action A).evalFrom i w=p i := by
    induction w with
    | nil => exact ⟨1,fun _ => rfl⟩
    | cons a w ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨a.val.trans p,fun i => h (a.val i)⟩

  -- TwoHoleEscape
  have triangle (B : Finset (Finset (Fin 6))) (existsEdge : B.Nonempty)
      (sizes : ∀ E∈B,E.card=2) (noCommon : ∀ i : (Fin 6), ∃ E∈B,i∉E)
      (inter : ∀ E∈B,∀ F∈B, (E∩F).Nonempty) :
      ∃ C : Finset (Fin 6), C.card≤3 ∧ ∀ E∈B,E⊆C := by
    obtain ⟨F,hF⟩ := existsEdge
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (sizes _ hF)
    obtain ⟨G,hG,na⟩ := noCommon a
    obtain ⟨v,hv⟩ := inter _ hF _ hG
    have vb : v=b := by
      have h := mem_inter.mp hv
      simp only [mem_insert,mem_singleton] at h
      rcases h.1 with rfl|ok
      · exact (na h.2).elim
      · exact ok
    have bg : b∈G := vb ▸ (mem_inter.mp hv).2
    obtain ⟨c,hc⟩ := card_pos.mp (show 0<(G.erase b).card by rw [card_erase_of_mem bg,sizes _ hG];decide)
    have cb : c≠b := (mem_erase.mp hc).1
    have cg : c∈G := (mem_erase.mp hc).2
    have ca : c≠a := fun eq => na (eq ▸ cg)
    have bgc : G={b,c} := by
      symm
      apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      rw [sizes _ hG,card_pair cb.symm]
    obtain ⟨J,hJ,nb⟩ := noCommon b
    obtain ⟨w,hw⟩ := inter _ hF _ hJ
    have aj : a∈J := by
      have h := mem_inter.mp hw
      simp only [mem_insert,mem_singleton] at h
      rcases h.1 with rfl|rfl
      · exact h.2
      · exact (nb h.2).elim
    obtain ⟨w',hw'⟩ := inter _ hG _ hJ
    have cj : c∈J := by
      rw [bgc] at hw'
      have h := mem_inter.mp hw'
      simp only [mem_insert,mem_singleton] at h
      rcases h.1 with rfl|rfl
      · exact (nb h.2).elim
      · exact h.2
    have acj : J={a,c} := by
      symm
      apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      rw [sizes _ hJ,card_pair ca.symm]
    refine ⟨{a,b,c},?_,?_⟩
    · have := card_insert_le a ({b,c} : Finset (Fin 6))
      rw [card_pair cb.symm] at this
      omega
    · intro E hE q hq
      obtain ⟨l,r,lr,rfl⟩ := card_eq_two.mp (sizes _ hE)
      obtain ⟨u,hu⟩ := inter _ hE _ hF
      obtain ⟨v,hv⟩ := inter _ hE _ hG
      obtain ⟨w,hw⟩ := inter _ hE _ hJ
      rw [bgc] at hv
      rw [acj] at hw
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv hw hq ⊢
      grind

  -- WeightedBallGrowth
  let cost {γ : Type} (p : γ → ℕ) (v : List γ) := (v.map p).sum

  have cost_nil {γ : Type} (p : γ → ℕ) : cost p []=0 := rfl

  have cost_cons {γ : Type} (p : γ → ℕ) (a : γ) (w : List γ) :
      cost p (a::w)=p a+cost p w := rfl

  have cost_append {γ : Type} (p : γ → ℕ) (u v : List γ) :
      cost p (u++v)=cost p u+cost p v := by simp [cost]

  let Stable {γ T : Type} (D : DFA γ T) (cheap : γ → Prop) (X : Finset T) : Prop :=
    ∀ x∈X,∀ a,cheap a → D.step x a∈X

  let Inside {γ T : Type} (D : DFA γ T) (p : γ → ℕ) (b : ℕ) (X U : Finset T) : Prop :=
    ∀ x∈X,∀ w : List γ, cost p w≤b → D.evalFrom x w∈U

  let Growth {γ T : Type} [Fintype T] (D : DFA γ T) (p : γ → ℕ) (b j : ℕ) : Prop :=
    ∀ X U : Finset T,X.Nonempty → U≠univ → Inside D p b X U → X.card+j≤U.card

  have start_inside {γ T : Type} {D : DFA γ T} {p : γ → ℕ} {b : ℕ} {X U : Finset T}
      (h : Inside D p b X U) : X⊆U := fun x hx => h x hx [] (by simp [cost])

  have widen {γ T : Type} [DecidableEq T] {D : DFA γ T} {p : γ → ℕ}
      {b now : ℕ} {X U : Finset T} (h : Inside D p b X U) (i : T) (hi : i∈X) (a : γ)
      (room : p a+now≤b) : Inside D p now (insert (D.step i a) X) U := by
    intro z hz w wl
    rcases mem_insert.mp hz with rfl|hx
    · exact h i hi (a::w) (by rw [cost_cons]; omega)
    · exact h z hx w (by omega)

  have full_can_leave {γ T : Type} [Fintype T] (D : DFA γ T)
      (reach : ∀ i j, ∃ w : List γ,D.evalFrom i w=j) (X : Finset T)
      (ne : X.Nonempty) (proper : X≠univ) : ∃ x∈X,∃ a,D.step x a∉X := by
    classical
    by_contra! closed
    have stay (w : List γ) (x) (hx : x∈X) : D.evalFrom x w∈X := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (closed x hx a)
    obtain ⟨i,hi⟩ := ne
    apply proper;apply eq_univ_of_forall;intro j
    obtain ⟨w,hw⟩ := reach i j
    exact hw ▸ stay w i hi

  have grow {γ T : Type} [Fintype T] [DecidableEq T] (D : DFA γ T) (p : γ → ℕ)
      (cheap : γ → Prop) (C P : ℕ) (cl : C≤P)
      (localPrice : ∀ a,cheap a → p a≤C) (fullPrice : ∀ a,p a≤P)
      (reach : ∀ i j, ∃ w : List γ,D.evalFrom i w=j)
      (noChain : ∀ X Y : Finset T, X.Nonempty → X⊂Y → Y≠univ →
          Stable D cheap X → Stable D cheap Y → False)
      (m : ℕ) : Growth D p (P+m*C) (m+1) := by
    classical
    have onlyCheap (m : ℕ) (Z X U : Finset T) (znon : Z.Nonempty) (zx : Z⊂X)
        (sz : Stable D cheap Z) (up : U≠univ) (ins : Inside D p (m*C) X U) :
        X.card+m≤U.card := by
      induction m generalizing X with
      | zero => simpa using card_le_card (start_inside ins)
      | succ m ih =>
        have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
        have notstable : ¬ Stable D cheap X := noChain Z X znon zx xp sz
        unfold Stable at notstable
        push Not at notstable
        obtain ⟨x,hx,a,cheapA,out⟩ := notstable
        have sub : X⊆insert (D.step x a) X := subset_insert _ _
        have ins' := widen ins x hx a (now:=m*C) (by have := localPrice a cheapA;rw [Nat.succ_mul];omega)
        have h := ih _ (lt_of_lt_of_le zx sub) ins'
        rw [card_insert_of_notMem out] at h
        omega
    induction m with
    | zero =>
      intro X U ne up ins
      have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
      obtain ⟨x,hx,a,out⟩ := full_can_leave D reach X ne xp
      have ins' := widen ins x hx a (now:=0) (by simpa using fullPrice a)
      have h := card_le_card (start_inside ins')
      rw [card_insert_of_notMem out] at h
      omega
    | succ m ih =>
      intro X U ne up ins
      have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
      by_cases blocked : Stable D cheap X
      · obtain ⟨x,hx,a,out⟩ := full_can_leave D reach X ne xp
        have ins' := widen ins x hx a (now:=(m+1)*C) (by have := fullPrice a;omega)
        have sx : X⊂insert (D.step x a) X := ssubset_insert out
        have h := onlyCheap (m+1) X _ U ne sx blocked up ins'
        rw [card_insert_of_notMem out] at h
        omega
      · unfold Stable at blocked
        push Not at blocked
        obtain ⟨x,hx,a,cheapA,out⟩ := blocked
        have ins' := widen ins x hx a (now:=P+m*C) (by have := localPrice a cheapA;rw [Nat.succ_mul];omega)
        have h := ih _ _ (ne.mono (subset_insert _ _)) up ins'
        rw [card_insert_of_notMem out] at h
        omega

  -- WeightedHoleEscape
  have moves {A : Set (Equiv.Perm (Fin 6))} (p : A → ℕ) (b t : ℕ)
      (two : Growth (action A) p b 2) (three : Growth (action A) p t 3)
      (H F : Finset (Fin 6)) (holes : H.card=2) (forbid : F.card=2) :
      ∃ w : List A, cost p w≤t+b ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
    classical
    let D := action A
    let pre (v : List A) := univ.filter (fun i => D.evalFrom i v ∈ F)
    let B := univ.filter (fun E : Finset (Fin 6) => ∃ v : List A, cost p v≤b ∧ pre v=E)
    have pre_mem (v : List A) (vl : cost p v≤b) : pre v∈B := mem_filter.mpr ⟨mem_univ _,v,vl,rfl⟩
    have pre_iff (v : List A) (i : (Fin 6)) : i∈pre v ↔ D.evalFrom i v∈F := by simp [pre]
    have sizes (E) (hE : E∈B) : E.card=2 := by
      obtain ⟨v,_,rfl⟩ := (mem_filter.mp hE).2
      obtain ⟨p,hp⟩ := eval_perm A v
      have eq : pre v=F.image p.symm := by
        ext i
        rw [pre_iff,hp]
        exact ⟨fun h => mem_image.mpr ⟨p i,h,p.symm_apply_apply i⟩,fun h => by
          obtain ⟨j,hj,rfl⟩ := mem_image.mp h;simpa using hj⟩
      rw [eq,card_image_of_injective _ p.symm.injective,forbid]
    have noCommon (i : (Fin 6)) : ∃ E∈B,i∉E := by
      by_contra! all
      have proper : F≠univ := by intro eq; rw [eq,card_univ,Fintype.card_fin] at forbid;omega
      have ball := two {i} F (by simp) proper (by
        intro x hx w wl; have hx' : x=i := by simpa using hx
        exact hx' ▸ (pre_iff w i).mp (all _ (pre_mem w wl)))
      rw [card_singleton,forbid] at ball
      omega
    have dis : ∃ E∈B,∃ G∈B,Disjoint E G := by
      by_contra! meet
      have inter (E) (hE : E∈B) (G) (hG : G∈B) : (E∩G).Nonempty := by
        exact not_disjoint_iff_nonempty_inter.mp (meet E hE G hG)
      obtain ⟨C,cardC,cover⟩ := triangle B ⟨_,pre_mem [] (by simp [cost])⟩ sizes noCommon inter
      have cf : Fᶜ≠univ := by
        intro eq;have h := congrArg Finset.card eq
        rw [card_compl,forbid] at h
        norm_num at h
      have cn : (Cᶜ).Nonempty := card_pos.mp (by rw [card_compl];simp;omega)
      have ball := two Cᶜ Fᶜ cn cf (by
        intro x hx w wl
        exact mem_compl.mpr (fun h => (mem_compl.mp hx) (cover _ (pre_mem w wl) ((pre_iff w x).mpr h))))
      rw [card_compl,card_compl,forbid] at ball
      simp at ball
      omega
    obtain ⟨E,hE,G,hG,dc⟩ := dis
    have upper : (E∪G).card≤4 := by rw [card_union_of_disjoint dc,sizes _ hE,sizes _ hG]
    have proper : E∪G≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at upper;omega
    obtain ⟨u,uL,escape⟩ : ∃ u : List A, cost p u≤t ∧ ∃ i∈H, D.evalFrom i u∉E∪G := by
      by_contra! all
      have ball := three H (E∪G) (card_pos.mp (by omega)) proper (fun x hx w wl => all w wl x hx)
      omega
    obtain ⟨i,hi,out⟩ := escape
    have non : ¬((H.image (fun j => D.evalFrom j u)∩E).Nonempty ∧ (H.image (fun j => D.evalFrom j u)∩G).Nonempty) := by
      rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
      let V := H.image (fun j => D.evalFrom j u)
      have outV : D.evalFrom i u∈V := mem_image_of_mem _ hi
      have vp := (mem_inter.mp hp).1
      have vq := (mem_inter.mp hq).1
      have pq : p≠q := fun eq => disjoint_left.mp dc (mem_inter.mp hp).2 (eq ▸ (mem_inter.mp hq).2)
      have eq : ({p,q}:Finset (Fin 6))=V := by
        apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
        rw [card_pair pq]
        exact card_image_le.trans holes.le
      rw [←eq] at outV
      rcases mem_insert.mp outV with h|h
      · exact out (mem_union_left _ (h ▸ (mem_inter.mp hp).2))
      · have h' := mem_singleton.mp h; exact out (mem_union_right _ (h' ▸ (mem_inter.mp hq).2))
    have chooseEdge : ∃ S∈B, Disjoint (H.image (fun j => D.evalFrom j u)) S := by
      by_cases d : Disjoint (H.image (fun j => D.evalFrom j u)) E
      · exact ⟨E,hE,d⟩
      · exact ⟨G,hG,by by_contra h;exact non ⟨not_disjoint_iff_nonempty_inter.mp d,not_disjoint_iff_nonempty_inter.mp h⟩⟩
    obtain ⟨S,hS,safe⟩ := chooseEdge
    obtain ⟨v,vL,rfl⟩ := (mem_filter.mp hS).2
    refine ⟨u++v,by simp only [cost_append];omega,disjoint_left.mpr ?_⟩
    intro x hx xf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp safe (mem_image_of_mem _ hj) ((pre_iff v _).mpr (by simpa [DFA.evalFrom_of_append,D] using xf))

  -- ThreePoolGrowth
  have no_chain {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
      (a : α) (e : (Fin 6) → Q) (c : Q → (Fin 6)) (einj : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
      (l k : ℕ) (lk : l≤k) (n : Fintype.card Q<6+3*l)
      (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s))) :
      ∀ X Y : Finset (Fin 6),X.Nonempty → X⊂Y → Y≠univ →
        Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X →
        Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Y → False := by
    classical
    intro X Y xnon xy yp sx sy
    let row (s : List α) (i : (Fin 6)) := c (M.evalFrom (e i) s)
    have reflected (Z : Finset (Fin 6)) (st : Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Z)
        (s : List α) (sl : s.length≤l) (i : (Fin 6)) : row s i∈Z ↔ i∈ Z := by
      let g := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (bij s (sl.trans lk)))
      have gk : g∈generator M e c k := ⟨s,sl.trans lk,fun _ => rfl⟩
      have gl : g∈generator M e c l := ⟨s,sl,fun _ => rfl⟩
      have into : Z.image (row s)⊆Z := image_subset_iff.mpr (fun j hj => st j hj ⟨g,gk⟩ gl)
      have eq : Z.image (row s)=Z := eq_of_subset_of_card_le into (by rw [card_image_of_injective _ (bij s (sl.trans lk))])
      constructor
      · intro h;rw [←eq] at h
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact (bij s (sl.trans lk) he) ▸ hj
      · exact fun z => into (mem_image_of_mem _ z)
    let pool (Z : Finset (Fin 6)) := univ.filter (fun q : Q => c q∈Z)
    have growPool (Z : Finset (Fin 6)) (ne : Z.Nonempty) (proper : Z≠univ)
        (pres : ∀ s : List α,s.length≤l → ∀ i∈Z,row s i∈Z) : Z.card+l≤(pool Z).card := by
      have s0 := bij [] (by simp)
      have onto := (Finite.injective_iff_bijective.mp s0).surjective
      obtain ⟨j,hj⟩ : ∃ j : (Fin 6),j∉Z := by by_contra! h;exact proper (eq_univ_of_forall h)
      obtain ⟨i,hi⟩ := onto j
      have np : pool Z≠univ := by
        intro eq
        have hh : e i∈pool Z := eq ▸ mem_univ _
        exact hj (hi ▸ (mem_filter.mp hh).2)
      have h := short_ball M reach (Z.image e) (pool Z) (ne.image _) np l (by
        intro q hq s sl
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        exact mem_filter.mpr ⟨mem_univ _,pres s sl i hi⟩)
      rwa [card_image_of_injective _ einj] at h
    have xsub : X⊆Y := xy.le
    have dx : (Y \ X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xsub).mp xy))
    have ynon : Yᶜ.Nonempty := by by_contra! hh;apply yp;simpa using congrArg (fun T : Finset (Fin 6) => Tᶜ) hh
    have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => xsub (eq ▸ mem_univ i)))
    have dp : Y \ X≠univ := by
      obtain ⟨i,hi⟩ := xnon
      intro eq;have h : i∈Y \ X := eq ▸ mem_univ _
      exact (mem_sdiff.mp h).2 hi
    have cp : Yᶜ≠univ := by
      obtain ⟨i,hi⟩ := xnon
      intro eq;have h : i∈Yᶜ := eq ▸ mem_univ _
      exact (mem_compl.mp h) (xsub hi)
    have a1 := growPool X xnon xp (fun s sl i h => (reflected X sx s sl i).mpr h)
    have a2 := growPool (Y \ X) dx dp (by
      intro s sl i hi
      obtain ⟨ay,ax⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(reflected Y sy s sl i).mpr ay,fun h => ax ((reflected X sx s sl i).mp h)⟩)
    have a3 := growPool Yᶜ ynon cp (by
      intro s sl i hi; exact mem_compl.mpr (fun h => mem_compl.mp hi ((reflected Y sy s sl i).mp h)))
    have px : pool X ⊆ pool Y := by
      intro i h;exact mem_filter.mpr ⟨mem_univ _,xsub (mem_filter.mp h).2⟩
    have e1 : pool (Y\X)=pool Y\pool X := by ext q;simp [pool]
    have e2 : pool Yᶜ=(pool Y)ᶜ := by ext q;simp [pool]
    rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xsub] at a2
    rw [e2,card_compl,card_compl,Fintype.card_fin] at a3
    have h1 := card_le_card xsub
    have h2 := card_le_card px
    have h3 := Y.card_le_univ
    have h4 := (pool Y).card_le_univ
    simp only [card_univ,Fintype.card_fin] at h3 h4
    omega

  -- CostedSixGate
  have shorten {α Q : Type} (M : DFA α Q) (e : (Fin 6) → Q) (A : Set (Equiv.Perm (Fin 6)))
      (p : A → ℕ) (b c : ℕ) (two : Growth (action A) p b 2) (three : Growth (action A) p c 3)
      (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
        ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
      (h : List α) (s : (Fin 6) → (Fin 6)) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
      (x y : (Fin 6)) (xy : x≠y) (hit : s x=s y) (R : Finset (Fin 6)) (size : R.card=5 ∨ R.card=4) :
      ∃ (t : List α) (T : Finset (Fin 6)), t.length≤(if R.card=5 then b else c+b)+h.length ∧
        T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
    classical
    let F : Finset (Fin 6) := {x,y}
    have ff : F.card=2 := card_pair xy
    obtain ⟨v,vl,safe⟩ : ∃ v : List A, cost p v≤(if R.card=5 then b else c+b) ∧
        Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
      rcases size with five|four
      · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
        obtain ⟨i,eq⟩ := card_eq_one.mp one
        obtain ⟨v,vl,out⟩ : ∃ v : List A,cost p v≤b ∧ (action A).evalFrom i v∉F := by
          by_contra! all
          have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at ff;omega
          have growth := two {i} F (by simp) proper (by
            intro x hx w wl;have hxi : x=i := by simpa using hx
            exact hxi ▸ all w wl)
          rw [card_singleton,ff] at growth;omega
        exact ⟨v,by simpa [five] using vl,by simpa [eq] using out⟩
      · have twoCard : Rᶜ.card=2 := by rw [card_compl,four];rfl
        obtain ⟨v,vl,safe⟩ := moves p b c two three Rᶜ F twoCard ff
        exact ⟨v,by simpa [four] using vl,safe⟩
    obtain ⟨perm,hp⟩ := eval_perm A v
    obtain ⟨u,ul,act⟩ := raw v
    let V := R.image perm
    have covers (i : (Fin 6)) (hi : i∈F) : i∈V := by
      apply mem_image.mpr
      refine ⟨perm.symm i,?_,perm.apply_symm_apply _⟩
      by_contra out
      exact disjoint_left.mp safe (mem_image.mpr ⟨perm.symm i,mem_compl.mpr out,by rw [hp,perm.apply_symm_apply]⟩) hi
    have loss : (V.image s).card<V.card := by
      apply lt_of_le_of_ne card_image_le
      intro eq
      have inj := injOn_of_card_image_eq eq
      exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
    have rv : V.card=R.card := card_image_of_injective _ perm.injective
    refine ⟨u++h,V.image s,?_,by omega,?_⟩
    · simp only [List.length_append]
      exact Nat.add_le_add_right (ul.trans vl) _
    · intro i hi
      refine ⟨s (perm i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
      rw [DFA.evalFrom_of_append,act,hp,gate]

  -- WeightedSixPrefix
  have compress {α Q : Type} (M : DFA α Q) (e : (Fin 6) → Q) (A : Set (Equiv.Perm (Fin 6)))
      (p : A → ℕ) (B C : ℕ) (two : Growth (action A) p B 2) (three : Growth (action A) p C 3)
      (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
        ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
      (h : List α) (s : (Fin 6) → (Fin 6)) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
      (x y : (Fin 6)) (xy : x≠y) (hit : s x=s y) (R : Finset (Fin 6)) (size : R.card≤5) :
      ∃ (t : List α) (T : Finset (Fin 6)), t.length≤2*B+C+2*h.length ∧ T.card≤3 ∧
        ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
    have low (V : Finset (Fin 6)) (hV : V.card≤4) : ∃ (u : List α) (W : Finset (Fin 6)),
        u.length≤C+B+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
      by_cases H : V.card≤3
      · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
      have four : V.card=4 := by omega
      obtain ⟨u,W,b,sz,act⟩ := shorten M e A p B C two three raw h s gate x y xy hit V (Or.inr four)
      exact ⟨u,W,by simpa [four] using b,by omega,act⟩
    by_cases hR : R.card≤4
    · obtain ⟨u,W,b,v,act⟩ := low R hR
      exact ⟨u,W,by omega,v,act⟩
    have five : R.card=5 := by omega
    obtain ⟨u,V,b,sz,act⟩ := shorten M e A p B C two three raw h s gate x y xy hit R (Or.inl five)
    obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
    refine ⟨u++l,W,?_,ws,?_⟩
    · simp only [five,if_true] at b;rw [List.length_append];omega
    · intro i hi
      obtain ⟨j,hj,hr⟩ := act i hi
      obtain ⟨k,hk,hl⟩ := last j hj
      exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

  have to_three {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (a : α) (e : (Fin 6) → Q) (c : Q → (Fin 6)) (entry : ∀ q, M.step q a=e (c q))
      (l k : ℕ) (lk : l≤k) (physical : ∀ x y, ∃ w : List α,M.evalFrom x w=y) (inj : Function.Injective e)
      (n : Fintype.card Q<6+3*l)
      (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
      (full : ∀ x : (Fin 6), orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
      (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
      ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤3 ∧ w.length≤3*(k+1)+4*(l+1)+3*v.length+4 := by
    classical
    let A := generator M e c k
    let s (i : (Fin 6)) := c (M.evalFrom (e i) v)
    let h := v++[a]
    have gate (i : (Fin 6)) : M.evalFrom (e i) h=e (s i) := by
      simpa [h,s,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
    have reach (i j : (Fin 6)) : ∃ w : List A, (action A).evalFrom i w=j := by
      obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
      obtain ⟨w,hw⟩ := positive A g
      exact ⟨w,(hw i).trans hg⟩
    let R := univ.image s
    have small : R.card≤5 := by
      have bound := R.card_le_univ
      by_contra! big
      have eq : R.card=(univ : Finset (Fin 6)).card := by simp at bound ⊢;omega
      exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩ := bad
    let cheap (b : A) := b.val∈generator M e c l
    let price (b : A) := if cheap b then l+1 else k+1
    have cp (b : A) (hb : cheap b) : price b≤l+1 := by simp [price,hb]
    have fp (b : A) : price b≤k+1 := by dsimp [price];split <;> omega
    have growth := grow (action A) price cheap (l+1) (k+1) (by omega)
      cp fp reach (no_chain M physical a e c inj entry l k lk n bij)
    have raw (u : List A) : ∃ t : List α,t.length≤cost price u ∧
        ∀ i,M.evalFrom (e i) t=e ((action A).evalFrom i u) := by
      induction u with
      | nil => exact ⟨[],by simp [cost],fun _ => rfl⟩
      | cons b u ih =>
        have one : ∃ s : List α, s.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) s)=b.val i := by
          by_cases available : cheap b
          · have eq : price b=l+1 := by simp [price,available]
            obtain ⟨s,sl,act⟩ := available
            exact ⟨s,by omega,act⟩
          · obtain ⟨s,sl,act⟩ := b.property
            exact ⟨s,by simp [price,available];omega,act⟩
        obtain ⟨s,sl,act⟩ := one
        obtain ⟨t,tl,act'⟩ := ih
        refine ⟨(s++[a])++t,by simp only [cost_cons,List.length_append,List.length_singleton];omega,?_⟩
        intro i
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
        change M.evalFrom (M.step (M.evalFrom (e i) s) a) t=_
        rw [entry,act,act'];rfl
    obtain ⟨t,T,len,sz,act⟩ := compress M e A price _ _ (growth 1) (growth 2) raw h s gate x y ne hit R small
    let w := a::(h++t)
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ T.image e := by
      intro q hq
      obtain ⟨p,_,rfl⟩ := mem_image.mp hq
      obtain ⟨j,hj,eq⟩ := act (s (c p)) (mem_image_of_mem _ (mem_univ _))
      exact mem_image.mpr ⟨j,hj,by simpa [w,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
    refine ⟨w,(card_le_card sub).trans (card_image_le.trans sz),?_⟩
    simp only [w,h,List.length_append,List.length_cons,List.length_nil] at len ⊢
    omega

  -- WeightSixSmall
  have five_image {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (a : α) (e : (Fin 6) → Q) (c : Q → (Fin 6)) (entry : ∀ q,M.step q a=e (c q))
      (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
      (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
    let s (i : (Fin 6)) := c (M.evalFrom (e i) v)
    have sz : (univ.image s).card≤5 := by
      have ub := (univ.image s).card_le_univ
      by_contra! big
      have eq : (univ.image s).card=(univ : Finset (Fin 6)).card := by simp at ub ⊢;omega
      exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
    have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
      intro q h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
    exact (card_le_card sub).trans (card_image_le.trans sz)

  let budget (n : ℕ) := if n=23 then 475 else if n=24 then 515 else 566

  have strong_exact {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
      (n : Fintype.card Q=23 ∨ Fintype.card Q=24 ∨ Fintype.card Q=25) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
    classical
    let S := univ.image (fun q => M.step q a)
    let ix : S ≃ (Fin 6) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
    let e (i : (Fin 6)) : Q := (ix.symm i).val
    let c (q : Q) : (Fin 6) := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
    have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
    have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
    have onto : Function.Surjective c := by
      intro i
      obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
      exact ⟨q,einj ((entry q).symm.trans eq)⟩
    let k := if Fintype.card Q≤23 then 9 else 10
    let l := if Fintype.card Q≤23 then 6 else 7
    have sizes : l≤k ∧ Fintype.card Q<6+3*l ∧ Fintype.card Q<6+2*k := by
      rcases n with hn|hn|hn <;> simp [k,l,hn]
    by_cases perm : ∀ v : List α, v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v))
    · have full := full_orbit M reach a e c einj entry k sizes.2.2 perm
      obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
      obtain ⟨u,h3,ul⟩ := to_three M a e c entry l k sizes.1 reach einj sizes.2.1 perm full v bad
      obtain ⟨w,hw,b⟩ := SixPairTail.finish M hs (by omega) a rank.le u h3
      refine ⟨w,hw,?_⟩
      rcases n with hn|hn|hn <;> simp [k,l,hn,budget,Nat.choose] at ul len b ⊢ <;> omega
    · push Not at perm
      obtain ⟨v,vl,bad⟩ := perm
      obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
      refine ⟨w,hw,?_⟩
      rcases n with hn|hn|hn <;> simp [k,hn,budget,Nat.choose] at vl b ⊢ <;> omega

  have strong {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
      (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
      (n : Fintype.card Q=23 ∨ Fintype.card Q=24 ∨ Fintype.card Q=25)
      (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
    by_cases six : (univ.image (fun q => M.step q a)).card=6
    · exact strong_exact M hs a six n reach
    · have sm : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
        change (univ.image (fun q => M.step q a)).card≤5;omega
      obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] sm
      refine ⟨w,hw,?_⟩
      rcases n with hn|hn|hn <;> norm_num [hn,budget,Nat.choose] at b ⊢ <;> omega

  exact strong M hs a rank n reach


namespace PricedFive
open Finset

/-- An affine lower bound on the number of pairs in one fiber. -/
theorem tangent (b k : ℕ) : k*b ≤ b.choose 2 + (k+1).choose 2 := by
  have step (i : ℕ) : (i+1).choose 2 = i.choose 2 + i := by
    rw [Nat.choose_succ_succ i 1, Nat.choose_one_right, Nat.add_comm]
  have diag (i : ℕ) : i*i = i.choose 2 + (i+1).choose 2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [step (i+1), step i]
      rw [step i] at ih
      nlinarith
  rcases Nat.le_total b k with h | h
  · induction k, h using Nat.le_induction with
    | base => exact (diag b).le
    | succ k h ih => rw [step (k+1)]; nlinarith
  · induction b, h using Nat.le_induction with
    | base => exact (diag k).le
    | succ b h ih => rw [step b]; nlinarith

theorem kernel_lower {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) (k : ℕ) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      k*Fintype.card Q ≤ P.card + (k+1).choose 2 *(univ.image (fun q => M.step q a)).card ∧
      ∀ S ∈ P, (S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let f := fun q => M.step q a
  let R := univ.image f
  let B := fun i => univ.filter (fun q => f q=i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    exact hij ((mem_filter.mp (hi hx)).2.symm.trans (mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R,(B i).card)=Fintype.card Q := by
    apply Eq.trans (sum_card_fiberwise_eq_card_filter univ R f)
    have e : univ.filter (fun i => f i∈R)=univ := by ext x;simp [R]
    rw [e,card_univ]
  have pool : P.card=∑ i ∈ R,(B i).card.choose 2 := by
    change (R.biUnion C).card=_
    rw [card_biUnion dis]
    simp only [C,card_powersetCard]
  refine ⟨P,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change k*Fintype.card Q≤P.card+(k+1).choose 2 *R.card
    have h := sum_le_sum (s:=R) (fun i _ => tangent (B i).card k)
    simpa [← Finset.mul_sum,count,Finset.sum_add_distrib,← pool,Nat.mul_comm R.card ((k+1).choose 2)] using h
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2.trans
      (mem_filter.mp ((mem_powersetCard.mp hi).1 hb)).2.symm

/-- A rank-five word pays for its final pair in original letters, using
the fiber-count inequality with any chosen integral slope k. -/
theorem priced {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6 ≤ Fintype.card Q) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) (k : ℕ) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (9*v.length+7*Fintype.card Q-24) +
        ((Fintype.card Q).choose 2 - (k*Fintype.card Q - 5*((k+1).choose 2))) := by
  let K : DFA Unit Q := { start := M.start, accept := Set.univ, step := fun q _ => M.evalFrom q v }
  obtain ⟨P,sub,size,quick⟩ := kernel_lower K () k
  change k*Fintype.card Q ≤ P.card + (k+1).choose 2 * (univ.image (fun q => M.evalFrom q v)).card at size
  have upper := Nat.mul_le_mul_left ((k+1).choose 2) rank
  rw [Nat.mul_comm _ 5] at upper
  obtain ⟨u,hu,ul⟩ := RankSixBalance.four_of_five M hs hn v rank
  obtain ⟨w,hw,wl⟩ := pair_pool_reset M hs (by omega) u hu P v.length sub
    (fun S h => ⟨v,le_rfl,quick S h⟩)
  exact ⟨w,hw,by omega⟩

end PricedFive

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∃ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 6) → Fintype.card Q ≤ 22 →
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
    (29 ≤ Fintype.card Q → ∀ u : List α, u.length ≤ Fintype.card Q →
      6 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) →
    (∀ u : List α, (9*u.length+7*Fintype.card Q-24) +
        ((Fintype.card Q).choose 2 - ((Fintype.card Q/5)*Fintype.card Q -
          5*((Fintype.card Q/5+1).choose 2))) ≤ (Fintype.card Q-1)^2 →
      6 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) →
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
      · by_cases mid : 23 ≤ Fintype.card Q
        · obtain ⟨a,ha⟩ := low
          have dim : Fintype.card Q = 23 ∨ Fintype.card Q = 24 ∨ Fintype.card Q = 25 := by omega
          obtain ⟨w,hw,b⟩ := short_returns_small M hs a ha dim reach
          refine ⟨w,hw,?_⟩
          rcases dim with h|h|h <;> simp [h] at b ⊢ <;> omega
        · exact hlow M hn hs reach hard norank3 low (by omega) noCert
    · by_cases short : 29 ≤ Fintype.card Q ∧ ∃ u : List α, u.length ≤ Fintype.card Q ∧
          (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5
      · obtain ⟨dim,u,hlen,rank⟩ := short
        exact ShortRankFiveWord.square M hs u rank hlen dim
      · by_cases priced : ∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 5 ∧
          (9*u.length+7*Fintype.card Q-24) +
        ((Fintype.card Q).choose 2 - ((Fintype.card Q/5)*Fintype.card Q -
          5*((Fintype.card Q/5+1).choose 2))) ≤ (Fintype.card Q-1)^2
        · obtain ⟨u,rank,price⟩ := priced
          obtain ⟨w,hw,hl⟩ := PricedFive.priced M hs (by omega) u rank (Fintype.card Q/5)
          exact ⟨w,hw,hl.trans price⟩
        · apply hhigh M hn hs reach hard norank3 _ _ _ noCert
          · intro a; by_contra! ha; exact low ⟨a,by omega⟩
          · intro dim u len; by_contra! hu; exact short ⟨dim,u,len,by omega⟩
          · intro u budget; by_contra! hu; exact priced ⟨u,by omega,budget⟩
  · obtain ⟨u,P,d,hu,hP,fast,bound⟩ := Classical.not_not.mp noCert
    obtain ⟨w,hw,hl⟩ := entrance_reset M hs hn u hu P d hP fast
    exact ⟨w,hw,hl.trans bound⟩


end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R4
