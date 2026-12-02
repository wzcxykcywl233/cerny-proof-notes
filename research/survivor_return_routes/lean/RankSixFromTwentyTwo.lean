import TwentyTwoStrong
import RankSixFromTwentyThree

/-! The unrestricted 22-state theorem and the resulting all-n≥22
quadratic bound in the original alphabet. -/
namespace RankSixTwentyTwo
open Finset SixReturnMotion CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

private theorem strong21_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=21) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤420 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,einj ((entry q).symm.trans eq)⟩
  let k := 8
  let l := 6
  have sizes : l≤k ∧ Fintype.card Q<6+3*l ∧ Fintype.card Q<6+2*k := by
    simp [k,l,n]
  by_cases perm : ∀ v : List α, v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v))
  · have full := full_orbit M reach a e c einj entry k sizes.2.2 perm
    obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    obtain ⟨u,h3,ul⟩ := WeightedSixPrefix.to_three M a e c entry l k sizes.1 reach einj sizes.2.1 perm full v bad
    obtain ⟨w,hw,b⟩ := SixPairTail.finish M hs (by omega) a rank.le u h3
    refine ⟨w,hw,?_⟩
    simp [k,l,n,Nat.choose] at ul len b;omega
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    refine ⟨w,hw,?_⟩
    simp [k,n,Nat.choose] at vl b;omega

theorem strong21 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=21)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤420 := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong21_exact M hs a six n reach
  · have sm : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
      change (univ.image (fun q => M.step q a)).card≤5;omega
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] sm
    refine ⟨w,hw,?_⟩
    norm_num [n,Nat.choose] at b;omega

theorem at22 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=22) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤440 := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  by_cases all : D=univ
  · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w=y := by
      have mem (q : Q) : q∈D := by simp [all]
      obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
      exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val h⟩
    exact strong M hs a rank n reach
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
      1+6*(Fintype.card Q-D.card)+s.length≤440 := by
    by_cases large : 21≤Fintype.card D
    · have mid : Fintype.card D=21 := by omega
      obtain ⟨s,hw,b⟩ := strong21 R syncD a rankD mid reachD
      exact ⟨s,hw,by omega⟩
    by_cases medium : 6≤Fintype.card D
    · obtain ⟨s,hw,len⟩ := RankSixBalance.coarse R syncD medium a rankD
      have up : (Fintype.card D).choose 2≤(20:ℕ).choose 2 := Nat.choose_le_choose _ (by omega)
      rw [size] at up len
      norm_num [Nat.choose] at up
      refine ⟨s,hw,?_⟩
      omega
    · obtain ⟨s,hw,len⟩ := CernyTerminalBudgets.small_power R syncD
      have up : 2^(Fintype.card D)≤32 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
      refine ⟨s,hw,?_⟩
      omega
  obtain ⟨s,hw,sz⟩ := get
  obtain ⟨v,_,_,ret,b⟩ := splice_restricted M D d closed hs [a] 6 rank s hw
  exact ⟨[a]++v++s,ret,b.trans (by simpa only [List.length_singleton] using sz)⟩


theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 22≤Fintype.card Q) : ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases larger : 23≤Fintype.card Q
  · exact RankSixFromTwentyThree.square M hs a rank larger
  have hm : Fintype.card Q=22 := by omega
  obtain ⟨w,hw,b⟩ := at22 M hs a rank hm
  exact ⟨w,hw,by rw [hm];omega⟩

#print axioms at22
#print axioms square
end RankSixTwentyTwo
