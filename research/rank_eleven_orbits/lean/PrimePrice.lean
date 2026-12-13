import PrimeOrder
import CyclePrice
import LargeOrbit

/-! At an odd prime rank, a proper short-return orbit of at least
three labels rules out the only obstruction to the odd fee.
The final pair pays one short return plus the odd fees and projection. -/
namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow SplitWindow ChromaticFive OddCycle
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem primeOrbitPair (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (h : ℕ) (prime : Nat.Prime (2*h+3))
    (e : Fin (2*h+3)→Q) (c : Q→Fin (2*h+3)) (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (U : Finset (Fin (2*h+3))) (big : 3≤U.card) (proper : U≠univ) (st : Invar M e c l U)
    (connected : ∀ i∈U,∀ j∈U,∃ w : List (Letter α l),(action M e c l).evalFrom i w=j)
    (B : ℕ→ℕ) (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B h+(l+1)+Fintype.card Q) := by
  let D:=action M e c l
  let g (b : Letter α l) (i : Fin (2*h+3)) := D.step i b
  have no : ∀ f,¬TightOdd.Preserves g f := by
    intro f yes
    have small:=PrimeOrder.smallOrbit (by omega) prime D f (fun b => perm b.val b.property)
      yes U proper (fun i hi b => (st b.val b.property i).mpr hi) connected
    omega
  have words (b) : ∃ w : List α,w.length≤l+1 ∧ ∀ i,M.evalFrom (e i) w=e (g b i) := by
    refine ⟨b.val++[a],by simp;exact b.property,?_⟩
    intro i
    rw [DFA.evalFrom_of_append]
    exact entry _
  have paint : Paint M id (2*h+3-1) (oddFee B h) := by
    rw [show 2*h+3-1=2*h+2 by omega]
    exact paintOdd M B h price
  have pair:=TightOdd.final M hs [a] e c entry _ _ paint g words no
  simpa only [List.length_singleton,Nat.add_right_comm _ 1 (Fintype.card Q),
    Nat.add_sub_cancel] using pair

theorem primeThreePair (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (h : ℕ) (prime : Nat.Prime (2*h+3)) (ge : 7≤2*h+3)
    (e : Fin (2*h+3)→Q) (c : Q→Fin (2*h+3)) (entry : ∀ q,M.step q a=e (c q))
    (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<2*h+3+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k)
    (B : ℕ→ℕ) (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B h+(l+1)+Fintype.card Q) := by
  obtain ⟨U,big,proper,st,connected⟩:=largeOrbitAt M reach e c ei onto l k lk
    (by simpa using size) perm multi
  rw [Fintype.card_fin] at big
  exact primeOrbitPair M hs a h prime e c entry l (fun u ul => perm u (ul.trans lk))
    U (by omega) proper st connected B price

#print axioms primeOrbitPair
#print axioms primeThreePair
end LongReturns.Window55
