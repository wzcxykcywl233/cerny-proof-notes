import LatestReduction
import ElevenMiddle
import WordTests
import JointRoute
import Close34
import SevenFrom20
import NineFrom47
import TenFrom68
import ElevenFrom96

/-! A sufficient residual hypothesis, attached to the updated H4.
No existence or proof of Remaining is assumed except as the premise
of reduce. -/
namespace LongReturns.Window54
open Finset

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
    (∀ v : List α,
      (19 * v.length + 18 * n ≤ B + 67 →
        7 ≤ rank v) ∧
      (30 * v.length + 29 * n ≤ B + 130 →
        8 ≤ rank v) ∧
      (45 * v.length + 44 * n ≤ B + 227 →
        9 ≤ rank v) ∧
      (67 * v.length + 66 * n ≤ B + 391 →
        10 ≤ rank v) ∧
      (96 * v.length + 95 * n ≤ B + 629 →
        11 ≤ rank v)) →
    (∀ a : α,
      (21≤n → 8≤letterRank a) ∧
      (35≤n → 9≤letterRank a) ∧
      (52≤n → 10≤letterRank a) ∧
      (77≤n → 11≤letterRank a)) →
    (∀ b u : List α, ¬((rank b ≤ 7 ∧ rank u ≤ 6 ∧
       8*b.length + 11*u.length + 18*n ≤ B + 64) ∨
     (rank b ≤ 8 ∧ rank u ≤ 7 ∧
       15*b.length + 15*u.length + 29*n ≤ B + 122) ∨
     (rank b ≤ 9 ∧ rank u ≤ 8 ∧
       23*b.length + 22*u.length + 44*n ≤ B + 215) ∨
     (rank b ≤ 10 ∧ rank u ≤ 9 ∧
       38*b.length + 29*u.length + 66*n ≤ B + 368))) →
    (∀ a : α,
      (20≤n → 8≤letterRank a) ∧
      (31≤n → 9≤letterRank a) ∧
      (47≤n → 10≤letterRank a) ∧
      (68≤n → 11≤letterRank a) ∧
      (96≤n → 12≤letterRank a)) →
    (∀ b : List α, ¬single (rank b) b.length n B) →
    (∀ b u : List α, ¬adjacent (rank b) (rank u) b.length u.length n B) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B

theorem reduce (h : Remaining) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α Q inst dec M
  dsimp only
  intro n hs reach pairs low three seven five old letter joint
  by_contra slow
  apply slow
  refine h M n hs reach pairs low three seven five old letter joint ?_ ?_ ?_
  · intro a
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro ge;by_contra! small
      exact slow (sevenFrom20 M hs a (by omega) ge)
    · intro ge;by_contra! small
      exact slow (eightFrom31 M hs a (by omega) ge)
    · intro ge;by_contra! small
      exact slow (nineFrom47 M hs a (by omega) ge)
    · intro ge;by_contra! small
      exact slow (tenFrom68 M hs a (by omega) ge)
    · intro ge;by_contra! small
      exact slow (elevenFrom96 M hs a (by omega) ge)
  · exact fun b p => slow (payOne M hs (by omega) b _ p)
  · exact fun b u p => slow (payTwo M hs (by omega) b u _ p)

#print axioms sevenFrom20
#print axioms eightFrom31
#print axioms nineFrom47
#print axioms tenFrom68
#print axioms elevenFrom96
#print axioms at34
#print axioms nineCases
#print axioms routeFromTable
#print axioms OddCycle.reset
#print axioms reduce
end LongReturns.Window54
