import WeightSixSmall

/-! The original-letter rank-six quadratic bound for all n≥23, using the
weighted ball argument in dimensions 23 and 24. -/
namespace RankSixFromTwentyThree
open Finset CernyTerminalSplice

theorem at23or24 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=23 ∨ Fintype.card Q=24) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  by_cases all : D=univ
  · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w=y := by
      have mem (q : Q) : q∈D := by simp [all]
      obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
      exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val h⟩
    exact strong M hs a rank (Or.inr n) reach
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,all⟩)
  let R := restricted M D d closed
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ univ.image (fun q => M.step q a) := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have rankD : U.card≤6 := by
    have le := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at le
    omega
  have size : Fintype.card D=D.card := Fintype.card_coe _
  have get : ∃ s : List α, R.IsSynchronizingWord s ∧
      1+6*(Fintype.card Q-D.card)+s.length≤budget (Fintype.card Q) := by
    by_cases large : 22≤Fintype.card D
    · have mid : Fintype.card D=22 ∨ Fintype.card D=23 := by omega
      obtain ⟨s,hw,b⟩ := strong R syncD a rankD (by omega) reachD
      refine ⟨s,hw,?_⟩
      rcases mid with hm|hm <;> rcases n with hn|hn <;> simp [hm,hn,budget] at b ⊢ <;> omega
    by_cases medium : 6≤Fintype.card D
    · obtain ⟨s,hw,len⟩ := RankSixBalance.coarse R syncD medium a rankD
      have up : (Fintype.card D).choose 2≤(21:ℕ).choose 2 := Nat.choose_le_choose _ (by omega)
      rw [size] at up len
      norm_num [Nat.choose] at up
      refine ⟨s,hw,?_⟩
      rcases n with hn|hn <;> simp [hn,budget] <;> omega
    · obtain ⟨s,hw,len⟩ := CernyTerminalBudgets.small_power R syncD
      have up : 2^(Fintype.card D)≤32 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
      refine ⟨s,hw,?_⟩
      rcases n with hn|hn <;> simp [hn,budget] <;> omega
  obtain ⟨s,hw,sz⟩ := get
  obtain ⟨v,_,_,ret,b⟩ := splice_restricted M D d closed hs [a] 6 rank s hw
  exact ⟨[a]++v++s,ret,b.trans (by simpa only [List.length_singleton] using sz)⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 23≤Fintype.card Q) : ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases large : 25≤Fintype.card Q
  · exact RankSixTwentyFive.square M hs a rank large
  have small : Fintype.card Q=23 ∨ Fintype.card Q=24 := by omega
  obtain ⟨w,hw,b⟩ := at23or24 M hs a rank small
  refine ⟨w,hw,?_⟩
  rcases small with hn|hn <;> norm_num [hn,budget] at b ⊢ <;> omega

#print axioms at23or24
#print axioms square
end RankSixFromTwentyThree
