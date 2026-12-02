import TwentyOneStrong
import RankSixFromTwentyTwo

/-! True-terminal splicing completes the rank-six-original-letter bound at 21 states. -/
namespace RankSixTwentyOne
open Finset SixReturnMotion CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
open RankSixTwentyTwo (five_image)
private theorem middle_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=19 ∨ Fintype.card Q=20) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(if Fintype.card Q=19 then 375 else 389) := by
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
  let k := if Fintype.card Q=19 then 7 else 8
  let l := 5
  have sizes : l≤k ∧ Fintype.card Q<6+3*l ∧ Fintype.card Q<6+2*k := by
    rcases n with hn|hn <;> simp [k,l,hn]
  by_cases perm : ∀ v : List α, v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v))
  · have full := full_orbit M reach a e c einj entry k sizes.2.2 perm
    obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    obtain ⟨u,h3,ul⟩ := WeightedSixPrefix.to_three M a e c entry l k sizes.1 reach einj sizes.2.1 perm full v bad
    obtain ⟨w,hw,b⟩ := SixPairTail.finish M hs (by omega) a rank.le u h3
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn <;> simp [k,l,hn,Nat.choose] at ul len b ⊢ <;> omega
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn <;> simp [k,hn,Nat.choose] at vl b ⊢ <;> omega

theorem middle {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=19 ∨ Fintype.card Q=20)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(if Fintype.card Q=19 then 375 else 389) := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact middle_exact M hs a six n reach
  · have sm : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
      change (univ.image (fun q => M.step q a)).card≤5;omega
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] sm
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn <;> norm_num [hn,Nat.choose] at b ⊢ <;> omega

theorem at21 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=21) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤400 := by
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
      1+6*(Fintype.card Q-D.card)+s.length≤400 := by
    by_cases large : 19≤Fintype.card D
    · have mid : Fintype.card D=19 ∨ Fintype.card D=20 := by omega
      by_cases m20 : Fintype.card D=20
      · obtain ⟨s,hw,b⟩ := middle R syncD a rankD mid reachD
        exact ⟨s,hw,by simp [m20] at b;omega⟩
      have m19 : Fintype.card D=19 := by omega
      obtain ⟨s,hw,b⟩ := RankSixBalance.coarse R syncD (by omega) a rankD
      have small := middle R syncD a rankD mid reachD
      obtain ⟨s',hw',b'⟩ := small
      exact ⟨s',hw',by simp [m19] at b';omega⟩
    by_cases medium : 6≤Fintype.card D
    · obtain ⟨s,hw,len⟩ := RankSixBalance.coarse R syncD medium a rankD
      have up : (Fintype.card D).choose 2≤(18:ℕ).choose 2 := Nat.choose_le_choose _ (by omega)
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
    (n : 21≤Fintype.card Q) : ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases larger : 22≤Fintype.card Q
  · exact RankSixTwentyTwo.square M hs a rank larger
  have hm : Fintype.card Q=21 := by omega
  obtain ⟨w,hw,b⟩  := at21 M hs a rank hm
  exact ⟨w,hw,by rw [hm];omega⟩

#print axioms at21
#print axioms square
end RankSixTwentyOne
