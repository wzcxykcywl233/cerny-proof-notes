import LatestH4
import ElevenFrom79
import More56
import SwitchPair
import Connected56

/-! Reduction to a stronger restriction of the H4 in rank_eleven_lts.
The old H4 used by Boundary88 is intentionally in a separate entry point. -/
namespace LongReturns.Frontier56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Remaining : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    let n := Fintype.card Q
    let B := (n - 1)^2
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let letterRank := fun a : α => (univ.image (fun q => M.step q a)).card
    13 ≤ n → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ n) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (n)^2 + 9 * p.length ≤ 3 * B →
      ¬ ∃ x y z : Q, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ letterRank a) →
    (∀ v : List α, 12*v.length + 11*n - 34 ≤ B →
      6 ≤ rank v) →
    (∀ a : α,
      (20≤n → 8≤letterRank a) ∧
      (31≤n → 9≤letterRank a) ∧
      (47≤n → 10≤letterRank a) ∧
      (67≤n → 11≤letterRank a) ∧
      (89≤n → 12≤letterRank a)) →
    (∀ b : List α, ¬((rank b≤6 ∧ 17*b.length+16*n≤B+57) ∨
     (rank b≤7 ∧ 27*b.length+26*n≤B+114) ∨
     (rank b≤8 ∧ 40*b.length+39*n≤B+195) ∨
     (rank b≤9 ∧ 60*b.length+59*n≤B+344) ∨
     (rank b≤10 ∧ 86*b.length+85*n≤B+555) ∨
     (rank b≤11 ∧ 119*b.length+118*n≤B+865))) →
    (∀ b u : List α, ¬((rank b≤6 ∧ rank u≤5 ∧ 7*b.length+5*u.length+11*n≤B+32) ∨
     (rank b≤7 ∧ rank u≤6 ∧ 7*b.length+10*u.length+16*n≤B+54) ∨
     (rank b≤8 ∧ rank u≤7 ∧ 16*b.length+12*u.length+27*n≤B+111) ∨
     (rank b≤9 ∧ rank u≤8 ∧ 20*b.length+20*u.length+39*n≤B+184) ∨
     (rank b≤10 ∧ rank u≤9 ∧ 36*b.length+25*u.length+60*n≤B+330) ∨
     (rank b≤11 ∧ rank u≤10 ∧ 47*b.length+36*u.length+82*n≤B+505) ∨
     (rank b≤6 ∧ rank u≤5 ∧ 6*b.length+6*u.length+11*n≤B+32) ∨
     (rank b≤8 ∧ rank u≤7 ∧ 15*b.length+13*u.length+27*n≤B+111) ∨
     (rank b≤10 ∧ rank u≤9 ∧ 35*b.length+26*u.length+60*n≤B+330))) →
    (∀ a : α, 79≤n → 12≤letterRank a) →
    (∀ a : α, 143≤n → 13≤letterRank a) →
    (∀ a : α, 207≤n → 14≤letterRank a) →
    (∀ a : α, 281≤n → 15≤letterRank a) →
    (∀ b : List α, ¬single (rank b) b.length n B) →
    (∀ b u : List α, ¬adjacent (rank b) (rank u) b.length u.length n B) →
    (∀ b : List α, ¬moreOne (rank b) b.length n B) →
    (∀ b u : List α, ¬moreTwo (rank b) (rank u) b.length u.length n B) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

set_option maxHeartbeats 1600000 in
theorem reduce (h : Remaining) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α Q inst dec M
  dsimp only
  intro n hs reach pairs low three seven five letter old joint
  by_contra slow
  apply slow
  refine h M n hs reach pairs low three seven five letter old joint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ge
    by_contra! small
    exact slow (Seven56.elevenFrom79 M hs a (by omega) ge)
  · intro a ge
    by_contra! small
    exact slow (twelveFrom143 M hs a (by omega) ge)
  · intro a ge
    by_contra! small
    exact slow (thirteenFrom207 M hs a (by omega) ge)
  · intro a ge
    by_contra! small
    exact slow (fourteenFrom281 M hs a (by omega) ge)
  · exact fun b p => slow (payOne M hs b _ p)
  · exact fun b u p => slow (payTwo M hs b u _ p)
  · exact fun b p => slow (extraOne M hs b _ p)
  · exact fun b u p => slow (extraTwo M hs b u _ p)
end LongReturns.Frontier56

#print axioms LongReturns.Seven56.strictHall
#print axioms LongReturns.Seven56.matchAway
#print axioms LongReturns.Seven56.atMostTwo
#print axioms LongReturns.Seven56.regular
#print axioms LongReturns.Seven56.cutEdge
#print axioms LongReturns.Seven56.noTwins
#print axioms LongReturns.Seven56.transversal
#print axioms LongReturns.Seven56.selectShape
#print axioms LongReturns.Seven56.testEdge
#print axioms LongReturns.Seven56.twoWords
#print axioms LongReturns.Row56.switchPrice
#print axioms LongReturns.Prices56.elevenTwo
#print axioms LongReturns.Prices56.eleven
#print axioms LongReturns.Seven56.withThree14
#print axioms LongReturns.Seven56.middleDouble
#print axioms LongReturns.OrbitWindow.late56Plus
#print axioms LongReturns.Seven56.elevenFrom83
#print axioms LongReturns.Seven56.fullRow
#print axioms LongReturns.Seven56.withThree12
#print axioms LongReturns.Seven56.elevenFrom82
#print axioms LongReturns.Frontier56.twelveFrom143
#print axioms LongReturns.Frontier56.thirteenFrom207
#print axioms LongReturns.Frontier56.fourteenFrom281
#print axioms LongReturns.Frontier56.payOne
#print axioms LongReturns.Frontier56.payTwo
#print axioms LongReturns.Seven56.outer56
#print axioms LongReturns.Seven56.holes
#print axioms LongReturns.Seven56.weighted56
#print axioms LongReturns.Seven56.selectWeighted
#print axioms LongReturns.Seven56.threeExtra
#print axioms LongReturns.Prices56.elevenExtraTwo
#print axioms LongReturns.Prices56.elevenExtra
#print axioms LongReturns.Seven56.withThreePlus
#print axioms LongReturns.OrbitWindow.late56Final
#print axioms LongReturns.Seven56.elevenFrom80
#print axioms LongReturns.Seven56.rebate
#print axioms LongReturns.Row56.oneHole
#print axioms LongReturns.Window55.nineCell
#print axioms LongReturns.Window55.starPair
#print axioms LongReturns.Seven56.depths79
#print axioms LongReturns.Seven56.elevenFrom79
#print axioms LongReturns.Frontier56.extraOne
#print axioms LongReturns.Frontier56.extraTwo
#print axioms LongReturns.Frontier56.reduce
