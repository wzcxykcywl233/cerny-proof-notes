import ThirteenStrong
import TerminalThirteen

/-! The square bound at rank six from 13 states, allowing transient states. -/
namespace RankSixFromThirteen
open Finset
theorem square {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6) (lower : 13≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  RankSixThirteen.assemble M hs a rank lower
    (fun n six reach => LongReturns.ThirteenStrong.strong M hs a six n reach)

theorem lastCase : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro α Q inst dec M n hs reach _ _ _ a rank _ _ _
  rw [n]
  exact LongReturns.ThirteenStrong.strong M hs a rank n reach

theorem parent : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 :=
  RankSixFromFourteen.residual lastCase

#print axioms square
#print axioms lastCase
#print axioms parent
end RankSixFromThirteen
