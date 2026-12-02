import FifteenSixteenBudget
import FourteenBudget
import NineteenTwentyStrong
import RankFiveFromTen

/-! Every proper terminal of a seventeen-state original rank-six table
admits a reset of length at most 254, independently of the transitive
six-point edge-radius computation. -/
namespace ProperSeventeen
open Finset CernyTerminalSplice

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=17) (proper : ¬∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤254 := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply proper
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun q => M.step q a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤6 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases six : U.card=6
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by change F.card≤_;rw [count,six];exact rank)
    have enter (q : Q) : M.step q a∈D := by
      have mem : M.step q a∈F := mem_image_of_mem _ (mem_univ q)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length≤253 := by
      by_cases large : 15≤Fintype.card D
      · have dims : Fintype.card D=15 ∨ Fintype.card D=16 := by omega
        obtain ⟨w,hw,b⟩ := FifteenSixteenBudget.strong_exact R syncD a six _ rfl dims reachD
        exact ⟨w,hw,by split at b <;> omega⟩
      by_cases mid : Fintype.card D=14
      · obtain ⟨w,hw,b⟩ := FourteenBudget.reset R syncD a six mid
        exact ⟨w,hw,by omega⟩
      have lower : 6≤Fintype.card D := by have u := U.card_le_univ;omega
      obtain ⟨w,hw,b⟩ := RankSixBalance.coarse R syncD lower a rankD
      have small := Nat.choose_le_choose 2 (show Fintype.card D≤13 by omega)
      rw [size] at b small
      norm_num [Nat.choose] at small
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun q => ?_⟩,by simp;omega⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step q a,enter q⟩)
  have five : U.card≤5 := by omega
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧ 1+6*(Fintype.card Q-D.card)+w.length≤254 := by
    by_cases ten : 10≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := RankFiveFromTen.reset R syncD a five ten
      refine ⟨w,hw,?_⟩
      have upper : Fintype.card D≤16 := by omega
      rw [←size,n]
      interval_cases h : Fintype.card D <;> simp [h] at b ⊢ <;> omega
    by_cases medium : 6≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := RankSixBalance.coarse R syncD medium a rankD
      have upper := Nat.choose_le_choose 2 (show Fintype.card D≤9 by omega)
      rw [size] at upper b
      norm_num [Nat.choose] at upper
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤32 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 6 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

#print axioms reset
end ProperSeventeen
