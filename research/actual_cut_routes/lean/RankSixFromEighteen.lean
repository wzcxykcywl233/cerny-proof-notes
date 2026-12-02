import FivePairedPrice
import SixEighteenBridge
import ShortFiveAllEighteen
import RankSixFromNineteen

/-! Original-word square bounds on arbitrary eighteen-state tables.
The rank-five witness may be any original word of length at most nine. -/
namespace RankSixFromEighteen
open Finset

theorem at18 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=18) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤289 :=
  SixEighteenBridge.at18 M (FivePairedPrice.reset M) hs a rank n

theorem shortFive {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (n : Fintype.card Q=18) (v : List α) (len : v.length≤9)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤289 :=
  ShortFiveAllEighteen.reset M (fun D d cl => FivePairedPrice.reset (CernyTerminalSplice.restricted M D d cl)) hs n v len rank

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 18≤Fintype.card Q) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases later : 19≤Fintype.card Q
  · exact RankSixNineteen.square M hs a rank later
  have eq : Fintype.card Q=18 := by omega
  obtain ⟨w,hw,b⟩ := at18 M hs a rank eq
  exact ⟨w,hw,by simpa [eq] using b⟩

#print axioms at18
#print axioms shortFive
#print axioms square
end RankSixFromEighteen
