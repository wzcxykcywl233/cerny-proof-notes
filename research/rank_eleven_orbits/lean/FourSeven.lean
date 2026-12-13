import SmallCenter
import SelectQuick
import Pivot34
import FiveCenter

/-! Seven positive returns suffice to pay for all four-orbit cases. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fourSeven (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X Y Z W : Finset I) (cx : Cell M e c l X) (cy : Cell M e c l Y)
    (cz : Cell M e c l Z) (cw : Cell M e c l W)
    (all : ∀ i,i∈X ∨ i∈Y ∨ i∈Z ∨ i∈W) (total : X.card+Y.card+Z.card+W.card=11)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (xw : Disjoint X W)
    (yz : Disjoint Y Z) (yw : Disjoint Y W) (zw : Disjoint Z W)
    (P Q' E : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') (p7 : PairIn M 7 E) :
    PairIn M 2 (P+Q'+E+7*(l+1)+Fintype.card Q) := by
  let R:=P+Q'+E
  let T:=R+7*(l+1)
  have rt : R≤T:=Nat.le_add_right _ _
  have paint : OddCycle.Paint M e 8 R:=OddCycle.pull M e _ _ (OddCycle.eightPaint M P Q' E p3 p5 p7)
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt (fun U u => paint U (by omega)) fail
  obtain ⟨A,B,C,D,ca,cb,cc,cd,cover,shape,hit,ac,bc⟩:=
    reorder7 M e c l X Y Z W cx cy cz cw all total xy xz xw yz yw zw (Blocked M e T) cross
  have fee : R+7*(l+1)≤T:=le_rfl
  have center : ∃ t,∀ i,WithinThree M e R t i := by
    rcases shape with ⟨cop,bound,sc,sd⟩|⟨sa,sb,sc,sd⟩|⟨sa,sb,sc,sd⟩
    · exact pivotSmall entry perm A B C D ca cb cc cd cop bound sc sd cover ac bc fee cross hit
    · exact pivot34 entry perm A B C D ca cb cc cd sa sb sc sd cover ac bc fee cross hit
    · exact pivot52 entry perm A B C D ca cb cc cd sa sb sc sd cover ac bc fee cross hit
  obtain ⟨t,near⟩:=center
  exact fail (relax (centerCost M hs reach a e c onto entry R paint t near)
    (Nat.add_le_add_right rt _))

#print axioms fourSeven
end LongReturns.Window55
