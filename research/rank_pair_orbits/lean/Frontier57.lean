import Root57
import Close74
import StrongPrice
import Quotient10
import SquareBarrier
import DoubleExit
import ThirdPrice

/-! Reduction for the H4 of rank_matching_lts. Do not import the
previous H4 under the same namespace in this module. -/
namespace LongReturns.Frontier57
open Finset ChromaticFive
def Remaining : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    let n := Fintype.card Q
    let B := (n - 1)^2
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let lr := fun a : α => (univ.image (fun q => M.step q a)).card
    13 ≤ n → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ n) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (n)^2 + 9 * p.length ≤ 3 * B →
      ¬ ∃ x y z : Q, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ lr a) →
    (∀ v : List α, 12*v.length + 11*n - 34 ≤ B →
      6 ≤ rank v) →
    (∀ a : α,
      (20≤n → 8≤lr a) ∧
      (31≤n → 9≤lr a) ∧
      (47≤n → 10≤lr a) ∧
      (67≤n → 11≤lr a) ∧
      (74≤n → 12≤lr a) ∧
      (143≤n → 13≤lr a) ∧
      (207≤n → 14≤lr a) ∧
      (281≤n → 15≤lr a)) →
    (∀ b u : List α,
    let P := fun (q r x y c : ℕ) => q≤n ∧ rank b≤r ∧
      ((rank u<r ∧ x*b.length+y*u.length+(x+y-1)*n≤B+c) ∨
       (x+2*y)*b.length+(x+2*y-1)*n≤B+c+y*(r-1))
    ¬(P 6 6 7 5 32 ∨ P 7 7 7 10 54 ∨ P 8 8 16 12 111 ∨
     P 9 9 20 20 184 ∨ P 10 10 36 25 330 ∨ P 11 11 47 36 505 ∨
     P 6 6 6 6 32 ∨ P 8 8 15 13 111 ∨ P 10 10 35 26 330 ∨
     P 7 7 8 9 54 ∨ P 8 8 14 12 101 ∨ P 9 9 18 18 152 ∨
     P 10 10 28 26 281 ∨ P 11 11 41 35 423 ∨ P 12 12 60 51 737 ∨
     P 13 13 91 64 1105 ∨ P 14 14 130 89 1789 ∨ P 9 8 16 10 91 ∨
     P 11 10 31 23 260 ∨ P 13 12 65 46 692 ∨ P 15 14 136 83 1723 ∨
     P 11 10 34 21 257 ∨ P 13 12 71 42 700 ∨ P 15 14 145 77 1747 ∨
     P 11 10 33 21 260 ∨ P 11 10 36 19 257 ∨ P 11 11 41 33 405 ∨
     P 13 12 66 41 654 ∨ P 13 13 83 65 1056 ∨ P 15 14 138 75 1654)) →
    (∀ b u z : List α, rank b≤11 → rank u≤10 → rank z≤9 →
      B+351<41*b.length+21*u.length+6*z.length+67*n) →
    (∀ b u z : List α, rank b≤11 → rank u≤10 → rank z≤9 →
      ∀ E : ℕ, PairIn M 9 E →
      B+130<28*b.length+8*u.length+6*z.length+41*n+13*E) →
    (∀ b u : List α, rank b≤11 → rank u≤10 →
      ∀ C : ℕ, PairIn M 10 C →
      B+234<41*b.length+14*u.length+54*n+19*C) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

theorem reduce (h : Remaining) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α Q inst dec M
  dsimp only
  intro n hs reach pairs low three seven five letter old joint
  by_contra slow
  apply slow
  refine h M n hs reach pairs low three seven five ?_ old joint ?_ ?_
  · intro a
    obtain ⟨ha,hb,hc,hd,_,hf,hg,hh⟩:=letter a
    refine ⟨ha,hb,hc,hd,?_,hf,hg,hh⟩
    intro ge
    by_contra! small
    exact slow (Window57.elevenFrom74 M hs a (by omega) ge)
  · intro b u z rb ru rz E p
    obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) b u z rb ru rz E p
    by_contra! cap
    exact slow ⟨w,hw,by omega⟩
  intro b u rb ru C p
  obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) b u rb ru C p
  by_contra! cap
  exact slow ⟨w,hw,by omega⟩

end LongReturns.Frontier57

#print axioms LongReturns.Window57.thin
#print axioms LongReturns.Window57.elevenFrom78
#print axioms LongReturns.Row56.dynamicPair
#print axioms LongReturns.Window57.threeSix
#print axioms LongReturns.Window57.tenAcross
#print axioms LongReturns.Window57.twoOrbits
#print axioms LongReturns.Window57.closedPrice
#print axioms LongReturns.Window55.pairOrDoubleExit
#print axioms LongReturns.Prices56.nineCosts
#print axioms LongReturns.Window57.quotient9
#print axioms LongReturns.Window57.pay
#print axioms LongReturns.Seven56.middleTrap
#print axioms LongReturns.OrbitWindow.late57
#print axioms LongReturns.Window57.lift57
#print axioms LongReturns.Window57.elevenFrom77
#print axioms LongReturns.Window57.elevenFrom76
#print axioms LongReturns.Row56.switchOrCell
#print axioms LongReturns.Window57.switchPrice75
#print axioms LongReturns.Window57.elevenFrom75
#print axioms LongReturns.Row56.risePairAt
#print axioms LongReturns.SplitWindow.lateSwitch
#print axioms LongReturns.Window57.smallNine
#print axioms LongReturns.Window57.bottom74
#print axioms LongReturns.Window57.large74
#print axioms LongReturns.Window57.table74
#print axioms LongReturns.Window57.fromTen
#print axioms LongReturns.Window57.short74
#print axioms LongReturns.Window57.elevenFrom74
#print axioms LongReturns.Window57.permutationPrice
#print axioms LongReturns.Window57.strongPermutationPrice
#print axioms LongReturns.Window57.strongQuotientHalf
#print axioms LongReturns.Window57.strongNineToSix
#print axioms LongReturns.SquareBarrier.barrier
#print axioms LongReturns.Frontier57.reduce
