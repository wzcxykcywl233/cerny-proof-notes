import Weighted56
import CountHoles
import Outer56
import SelectTen

/-! At k at least three the second independent projection can be three
labels larger than the first. No transitivity or strong connectivity. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem threeExtra (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  refine twoWide M hs k lo ge u b ru rb B price ?_
  intro R sym refl cap U uc
  exact weighted56 k lo R sym refl cap U uc
    (fun X xc miss => outer56 R sym refl k lo X xc cap miss)
    (fun X => holes R sym refl U X)

#print axioms threeExtra
end LongReturns.Seven56
