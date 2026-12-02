import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Terminal capture and suffix replay for a finite synchronizing DFA.
The hypotheses only require a nonempty closed subset, and the captured
survivors and the final suffix all use the same physical word. -/
namespace CernyTerminalSplice

open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem stays_inside {α Q : Type*} (M : DFA α Q) (D : Finset Q)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) (w : List α) :
    ∀ x ∈ D, M.evalFrom x w ∈ D := by
  induction w with
  | nil => simp
  | cons a w ih =>
    intro x hx
    exact ih (M.step x a) (closed x hx a)

theorem short_entry {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (D : Finset Q) (ne : D.Nonempty) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (x : Q) :
    ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ Fintype.card Q - D.card := by
  classical
  obtain ⟨v,y,hv⟩ := sync
  obtain ⟨b,hb⟩ := ne
  have hy : y ∈ D := hv b ▸ stays_inside M D closed v b hb
  have exitD : ∃ t : List α, M.evalFrom x t ∉ Dᶜ := by
    exact ⟨v, by simpa [hv x] using hy⟩
  obtain ⟨t,ht,hlen⟩ := short_exit M x Dᶜ exitD
  exact ⟨t, by simpa using ht, by simpa [Finset.card_compl] using hlen⟩

private theorem capture_list {α Q : Type*} (M : DFA α Q) (D : Finset Q) (L : ℕ)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (reach : ∀ x, ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ L)
    (xs : List Q) : ∀ u : List α, ∃ v : List α,
      v.length ≤ xs.length * L ∧ ∀ x ∈ xs, M.evalFrom x (u ++ v) ∈ D := by
  induction xs with
  | nil => intro u; exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    intro u
    obtain ⟨t,ht,hcost⟩ := reach (M.evalFrom x u)
    obtain ⟨v,hv,hh⟩ := ih (u ++ t)
    refine ⟨t ++ v, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [DFA.evalFrom_of_append] using
          stays_inside M D closed v (M.evalFrom (M.evalFrom q u) t) ht
      · simpa [List.append_assoc] using hh q hq

/-- Only survivors outside D have to be moved. -/
theorem capture_survivors {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (L : ℕ) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (reach : ∀ x, ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ L)
    (p : List α) :
    ∃ v : List α, v.length ≤ ((univ.image (fun x => M.evalFrom x p)) \ D).card * L ∧
      ∀ x, M.evalFrom x (p ++ v) ∈ D := by
  classical
  let T := univ.image (fun x => M.evalFrom x p)
  obtain ⟨v,hv,hcap⟩ := capture_list M D L closed reach (T \ D).toList []
  refine ⟨v, by simpa [T] using hv, ?_⟩
  intro x
  rw [DFA.evalFrom_of_append]
  by_cases hx : M.evalFrom x p ∈ D
  · exact stays_inside M D closed v _ hx
  · have hm : M.evalFrom x p ∈ T := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    simpa using hcap _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hm,hx⟩))

/-- A prefix of rank ≤ k and any reset suffix for D yield a reset word.
The case k=5 is the rank-five terminal splice. -/
theorem terminal_splice {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (ne : D.Nonempty) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (p : List α) (k : ℕ)
    (rank : (univ.image (fun x => M.evalFrom x p)).card ≤ k)
    (s : List α) (y : Q) (suffix : ∀ b ∈ D, M.evalFrom b s = y) :
    ∃ v : List α, v.length ≤ k * (Fintype.card Q - D.card) ∧
      (∀ x, M.evalFrom x (p ++ v) ∈ D) ∧ M.IsSynchronizingWord (p ++ v ++ s) ∧
      (p ++ v ++ s).length ≤ p.length + k * (Fintype.card Q - D.card) + s.length := by
  classical
  obtain ⟨v,hv,hcap⟩ := capture_survivors M D _ closed (short_entry M D ne closed sync) p
  have cost := hv.trans (Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans rank))
  refine ⟨v,cost,hcap,⟨y,fun x => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append]
    exact suffix _ (hcap x)
  · simp only [List.length_append]
    omega

#print axioms CernyTerminalSplice.terminal_splice

def restricted {α Q : Type*} (M : DFA α Q) (D : Finset Q) (d : D)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) : DFA α D where
  start := d
  step x a := ⟨M.step x.val a, closed _ x.property a⟩
  accept := {x | x.val ∈ M.accept}

theorem restricted_eval {α Q : Type*} (M : DFA α Q) (D : Finset Q) (d : D)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) (s : List α) (b : D) :
    ((restricted M D d closed).evalFrom b s).val = M.evalFrom b.val s := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => exact ih _

theorem splice_restricted {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (p : List α) (k : ℕ)
    (rank : (univ.image (fun x => M.evalFrom x p)).card ≤ k)
    (s : List α) (suffix : (restricted M D d closed).IsSynchronizingWord s) :
    ∃ v : List α, v.length ≤ k * (Fintype.card Q - D.card) ∧
      (∀ x, M.evalFrom x (p ++ v) ∈ D) ∧ M.IsSynchronizingWord (p ++ v ++ s) ∧
      (p ++ v ++ s).length ≤ p.length + k * (Fintype.card Q - D.card) + s.length := by
  obtain ⟨y,hy⟩ := suffix
  apply terminal_splice M D ⟨d.val,d.property⟩ closed sync p k rank s y.val
  intro b hb
  simpa [restricted_eval] using congrArg Subtype.val (hy ⟨b,hb⟩)

/-- The states reachable from a reset target give a nonempty closed,
strongly connected restriction, and its alphabet is the original alphabet. -/
theorem exists_terminal {α Q : Type*} [Fintype Q] (M : DFA α Q) (sync : M.IsSynchronizing) :
    ∃ (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D),
      (restricted M D d closed).IsSynchronizing ∧
      ∀ x y : D, ∃ w : List α, (restricted M D d closed).evalFrom x w = y := by
  classical
  obtain ⟨t,b,ht⟩ := sync
  let D := univ.filter (fun q => ∃ w : List α, M.evalFrom b w = q)
  have memD (q : Q) : q ∈ D ↔ ∃ w : List α, M.evalFrom b w=q := by simp [D]
  have hb : b ∈ D := (memD b).mpr ⟨[], rfl⟩
  have hc : ∀ x ∈ D, ∀ a, M.step x a ∈ D := by
    intro x hx a
    obtain ⟨w,hw⟩ := (memD x).mp hx
    exact (memD _).mpr ⟨w ++ [a], by simp [DFA.evalFrom_of_append,hw]⟩
  refine ⟨D,⟨b,hb⟩,hc,⟨t,⟨b,hb⟩,fun x => ?_⟩,?_⟩
  · apply Subtype.ext
    rw [restricted_eval,ht]
  · intro x y
    obtain ⟨v,hv⟩ := (memD _).mp y.property
    refine ⟨t ++ v,Subtype.ext ?_⟩
    rw [restricted_eval,DFA.evalFrom_of_append,ht,hv]

#print axioms CernyTerminalSplice.splice_restricted
#print axioms CernyTerminalSplice.exists_terminal
end CernyTerminalSplice


/- Finite bounds to splice a proper terminal into an eleven- or twelve-state table. -/
namespace CernyTerminalBudgets
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- A synchronizing restriction of 5 to 10 states admits a suffix of length ≤95. -/
theorem bounded_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 5)
    (low : 5 ≤ Fintype.card Q) (high : Fintype.card Q ≤ 10) :
    ∃ s, M.IsSynchronizingWord s ∧ s.length ≤ 95 := by
  have entry : ∃ u : List α, (univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      u.length ≤ Fintype.card Q - 2 := by
    change (univ.image (fun q => M.evalFrom q [a])).card ≤ 5 at ha
    by_cases h : (univ.image (fun q => M.evalFrom q [a])).card ≤ 4
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u,h1,h2⟩ := pin_image_compression M hs [a] (by omega)
    exact ⟨u,by omega,by simp only [List.length_singleton] at h2; omega⟩
  obtain ⟨u,hu,hl⟩ := entry
  obtain ⟨s,hs,hb⟩ := short_rank_four_reset M hs low a ha u hu
  refine ⟨s,hs,?_⟩
  generalize he : Fintype.card Q = m at low high hl hb
  interval_cases m <;> norm_num [Nat.choose] at hb <;> omega

/-- For a letter of rank ≤4, the rough bound leaves enough to deliver up
to five physical survivors, even from an ambient twelve-state table. -/
theorem bounded_four {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 4)
    (low : 5 ≤ Fintype.card Q) (high : Fintype.card Q ≤ 11) :
    ∃ s, M.IsSynchronizingWord s ∧ 1 + 5*(12-Fintype.card Q) + s.length ≤ 98 := by
  obtain ⟨s,hw,hlen⟩ := short_rank_four_reset M hs low a (by omega) [a] (by exact ha)
  refine ⟨s,hw,?_⟩
  simp only [List.length_singleton] at hlen
  generalize he : Fintype.card Q = m at low high hlen ⊢
  interval_cases m <;> norm_num [Nat.choose] at hlen ⊢ <;> omega

#print axioms CernyTerminalBudgets.bounded_five
#print axioms CernyTerminalBudgets.bounded_four
end CernyTerminalBudgets


/- A coarse finite-subset bound for small terminal components. -/
namespace CernyTerminalBudgets
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- A coarse bound for terminal restrictions of fewer than five states. -/
theorem small_power {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (sync : M.IsSynchronizing) : ∃ s, M.IsSynchronizingWord s ∧ s.length ≤ 2^Fintype.card Q := by
  classical
  let A : DFA α (Finset Q) := ⟨fun X a => X.image (fun q => M.step q a), univ, ∅⟩
  have replay (w : List α) (X : Finset Q) : A.evalFrom X w = X.image (fun q => M.evalFrom q w) := by
    induction w generalizing X with
    | nil => simp
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      change (X.image (fun q => M.step q a)).image _ = _
      simp [Finset.image_image, DFA.evalFrom_cons, Function.comp_def]
  let bad := univ.filter (fun X : Finset Q => 1 < X.card)
  have mem_bad (X : Finset Q) : X ∉ bad ↔ X.card ≤ 1 := by simp [bad]
  obtain ⟨v,q,hv⟩ := sync
  have hsmall : (A.evalFrom univ v).card ≤ 1 := by
    rw [replay]
    exact Finset.card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      rw [hv,hv])
  obtain ⟨t,ht,hle⟩ := short_exit A univ bad ⟨v,(mem_bad _).mpr hsmall⟩
  have h := (mem_bad _).mp ht
  rw [replay] at h
  refine ⟨t,sync_of_one M h,hle.trans ?_⟩
  simpa using Finset.card_le_univ bad

#print axioms CernyTerminalBudgets.small_power
end CernyTerminalBudgets

namespace CernyTerminalBudgets
open Finset CernyTerminalSplice

/-- The only recursive input is the eleven-state bound, used only on a
proper eleven-state terminal of a twelve-state table and only at full rank five. -/
theorem proper_terminal_eleven_twelve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 5)
    (n : Fintype.card Q=11 ∨ Fintype.card Q=12)
    (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ z, M.step x z ∈ D)
    (proper : D.card < Fintype.card Q) (syncD : (restricted M D d closed).IsSynchronizing)
    (eleven : D.card=11 → (univ.image (fun b : D => (restricted M D d closed).step b a)).card=5 →
      ∃ s, (restricted M D d closed).IsSynchronizingWord s ∧ s.length≤98) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ (if Fintype.card Q=11 then 98 else 110) := by
  classical
  let R := restricted M D d closed
  let T := univ.image (fun q => M.step q a)
  let U := univ.image (fun b : D => R.step b a)
  let V := U.image Subtype.val
  have vv : V.card=U.card := card_image_of_injective _ Subtype.val_injective
  have vin : V ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have rankD : U.card ≤5 := by
    change T.card ≤5 at ha
    have := card_le_card vin
    omega
  by_cases eq5 : U.card=5
  · have full : V=T := Finset.eq_of_subset_of_card_le vin (by change T.card≤5 at ha; rw [vv,eq5]; exact ha)
    have entr (x : Q) : M.step x a ∈ D := by
      have h : M.step x a ∈ T := mem_image.mpr ⟨x,mem_univ _,rfl⟩
      rw [←full] at h
      obtain ⟨y,_,he⟩ := mem_image.mp h
      exact he ▸ y.property
    have get : ∃ s, R.IsSynchronizingWord s ∧ s.length ≤ (if Fintype.card Q=11 then 97 else 109) := by
      by_cases m11 : D.card=11
      · obtain ⟨s,hw,h⟩ := eleven m11 eq5
        exact ⟨s,hw,by split_ifs <;> omega⟩
      · have md : Fintype.card D = D.card := Fintype.card_coe _
        have lt := card_le_univ U
        obtain ⟨s,hw,h⟩ := bounded_five R syncD a rankD (by omega) (by omega)
        exact ⟨s,hw,by split_ifs <;> omega⟩
    obtain ⟨s,⟨z,hz⟩,hsz⟩ := get
    refine ⟨[a]++s,⟨z.val,fun x => ?_⟩,?_⟩
    · change M.evalFrom (M.step x a) s = z.val
      simpa [R,restricted_eval] using congrArg Subtype.val (hz ⟨_,entr x⟩)
    · simp only [List.length_append,List.length_singleton]
      split_ifs at * <;> omega
  · have md : Fintype.card D = D.card := Fintype.card_coe _
    have get : ∃ s, R.IsSynchronizingWord s ∧ 1+5*(12-D.card)+s.length ≤ 98 := by
      by_cases low : 5 ≤ Fintype.card D
      · obtain ⟨s,hw,h⟩ := bounded_four R syncD a (by change U.card≤4; omega) low (by omega)
        exact ⟨s,hw,by omega⟩
      · obtain ⟨s,hw,h⟩ := small_power R syncD
        have h16 : 2^(Fintype.card D)≤16 := by
          apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show Fintype.card D≤4 by omega))
          decide
        exact ⟨s,hw,by omega⟩
    obtain ⟨s,hw,h⟩ := get
    obtain ⟨v,_,_,hres,hlen⟩ := splice_restricted M D d closed hs [a] 5 ha s hw
    refine ⟨[a]++v++s,hres,?_⟩
    simp only [List.length_singleton] at hlen
    apply hlen.trans
    rcases n with n|n <;> rw [n] <;> norm_num <;> omega
#print axioms proper_terminal_eleven_twelve
end CernyTerminalBudgets
