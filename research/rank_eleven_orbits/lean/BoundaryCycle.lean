import PrimeCycle
import CyclePrice
import LargeOrbit
import LastEleven
import NinetyFive

/-! The tight three-pool case of rank eleven. -/
namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow SplitWindow ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem orbitPair (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : Fin 11→Q) (c : Q→Fin 11) (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (U : Finset (Fin 11)) (big : 3≤U.card) (proper : U≠univ) (st : Invar M e c l U)
    (connected : ∀ i∈U,∀ j∈U,∃ w : List (Letter α l),(action M e c l).evalFrom i w=j)
    (B C E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p7 : PairIn M 7 E) (p9 : PairIn M 9 F) :
    PairIn M 2 (B+C+E+F+(l+1)+Fintype.card Q) := by
  let D:=action M e c l
  let g (b : Letter α l) (i : Fin 11) := D.step i b
  have no : ∀ f,¬TightOdd.Preserves g f := by
    intro f yes
    have changeAdj (i j : Fin 11) : PrimeCycle.Adj i j ↔ TightOdd.Adj i j := by
      unfold PrimeCycle.Adj TightOdd.Adj
      omega
    have small:=PrimeCycle.smallOrbit D f (fun b => perm b.val b.property)
      (fun b i j h => (changeAdj _ _).mpr (yes b i j ((changeAdj i j).mp h)))
      U proper (fun i hi b => (st b.val b.property i).mpr hi) connected
    omega
  have words (b) : ∃ w : List α,w.length≤l+1 ∧ ∀ i,M.evalFrom (e i) w=e (g b i) := by
    refine ⟨b.val++[a],by simp;exact b.property,?_⟩
    intro i
    rw [DFA.evalFrom_of_append]
    exact entry _
  have paint:=OddCycle.globalStep M 8 _ F (by decide) (OddCycle.eightPaint M B C E p3 p5 p7) p9
  have price:=TightOdd.final M hs [a] e c entry (B+C+E+F) (l+1) paint g words no
  simpa only [List.length_singleton,Nat.add_right_comm _ 1 (Fintype.card Q),
    Nat.add_sub_cancel] using price

theorem exactDepth (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=95) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length=29) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8834 := by
  apply SplitEleven.at95 M hs a size reach e c ei onto entry v depth bad earlier
  intro _ multi
  obtain ⟨U,big,proper,st,connected⟩:=largeOrbit M reach e c ei onto 28 (by decide)
    (by omega) (fun u h => earlier u (by omega)) multi
  exact orbitPair M hs a e c entry 1 (fun u h => earlier u (by omega)) U
    (by omega) proper st connected

theorem pending95 : Boundary95.Pending95 := by
  intro α Q inst dec M hs a _ reach n e c ei onto entry v d bad earlier
  obtain ⟨w,hw,wl⟩:=exactDepth M hs a n reach e c ei onto entry v d bad earlier
  exact ⟨w,hw,by omega⟩

theorem elevenFrom95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 95≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  Boundary95.elevenFrom95_of_pending pending95 M hs a rank ge

#print axioms orbitPair
#print axioms exactDepth
#print axioms pending95
#print axioms elevenFrom95
end LongReturns.Window55
