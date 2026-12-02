import NineteenTwentyStrong
import RankSixFromTwentyOne

/-! Nineteen- and twenty-state budgets for arbitrary complete synchronizing
tables, including transient states. -/
namespace RankSixNineteen
open Finset CernyTerminalSplice

theorem at19or20 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=19 ∨ Fintype.card Q=20) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  by_cases all : D=univ
  · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w=y := by
      have mem (q : Q) : q∈D := by simp [all]
      obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
      exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val h⟩
    exact strong M hs a rank _ rfl (by omega) reach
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
    by_cases large : 16≤Fintype.card D
    · have mid : Fintype.card D=16 ∨ Fintype.card D=17 ∨ Fintype.card D=18 ∨ Fintype.card D=19 := by omega
      obtain ⟨s,hw,b⟩ := strong R syncD a rankD _ rfl (by omega) reachD
      refine ⟨s,hw,?_⟩
      rcases mid with hm|hm|hm|hm <;> rcases n with hn|hn <;> simp [hm,hn,budget] at b ⊢ <;> omega
    by_cases medium : 6≤Fintype.card D
    · obtain ⟨s,hw,len⟩ := RankSixBalance.coarse R syncD medium a rankD
      have up : (Fintype.card D).choose 2≤(15:ℕ).choose 2 := Nat.choose_le_choose _ (by omega)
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
    (n : 19≤Fintype.card Q) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases later : 21≤Fintype.card Q
  · exact RankSixTwentyOne.square M hs a rank later
  have dim : Fintype.card Q=19 ∨ Fintype.card Q=20 := by omega
  obtain ⟨w,hw,b⟩ := at19or20 M hs a rank dim
  refine ⟨w,hw,?_⟩
  rcases dim with hn|hn <;> norm_num [hn,budget] at b ⊢ <;> omega

#print axioms at19or20
#print axioms square
end RankSixNineteen
