import SixteenSecond
import SixteenLongOnly
import ProperSixteen

/-! Original-word square bound for any synchronizing table with at least
sixteen states and a letter of image size at most six. -/
namespace RankSixFromSixteen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (six : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (reach : ∀ x y,∃ u : List α,M.evalFrom x u=y) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact six)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases all6 : ∀ v : List α,v.length≤6 → Function.Injective (row M e c v)
  · exact SixteenLongOnly.ofPerm M hs a six n reach e c ei onto entry all6
  by_cases five : ∀ v : List α,v.length≤5 → Function.Injective (row M e c v)
  swap
  · push Not at five
    obtain ⟨v,vl,bad⟩ := five
    exact SixteenSecond.reset M hs a six n reach (a::(v++[a])) (by simp;omega) (RankSixTwentyTwo.five_image M a e c entry v bad)
  push Not at all6
  obtain ⟨v,vl,bad⟩ := all6
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 5)) i=Set.univ
  · have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 4 5 (by decide) (by omega) five
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 16 n (by decide) 4 5 (by decide) chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have cut := SparseGate.boundary M reach e c ei onto [a] entry 1 5 (by decide)
    (by simp [I,n]) (by simp [I,n]) (by simp [I,n]) five full v vl bad
  exact SixteenFinish.sixCut M hs a six n (by simpa [I,n] using cut)

theorem at16 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6) (n : Fintype.card Q=16) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  by_cases connected : ∀ x y,∃ u : List α,M.evalFrom x u=y
  swap
  · exact ProperSixteen.reset M hs a rank n connected
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong M hs a six n connected
  obtain ⟨w,hw,b⟩ := RankFiveFromTen.reset M hs a (show (univ.image (fun q => M.step q a)).card≤5 by omega) (by omega)
  exact ⟨w,hw,by simpa [n] using b⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6) (n : 16≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases later : 17≤Fintype.card Q
  · exact RankSixFromSeventeen.square M hs a rank later
  have eq : Fintype.card Q=16 := by omega
  obtain ⟨w,hw,b⟩ := at16 M hs a rank eq
  exact ⟨w,hw,by simpa [eq] using b⟩

#print axioms strong
#print axioms at16
#print axioms square
end RankSixFromSixteen
