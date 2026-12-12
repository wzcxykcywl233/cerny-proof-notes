import RankSevenFromTwentyOne
import SevenEight
import NineTen
import RankFilter

/-! A sufficient residual statement for the high-rank H2. This module
does not assert the residual statement or the conjecture. -/
namespace LongReturns.NewFrontier
open Finset LowWord.Reuse OrbitWindow

def TwoWords {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (b u : List α) (L : ℕ) : Prop :=
  let r:=(univ.image (fun q => M.evalFrom q b)).card
  let s:=(univ.image (fun q => M.evalFrom q u)).card
  let n:=Fintype.card Q
  (r≤7 ∧ s≤6 ∧ 8*b.length+11*u.length+18*n≤L+64) ∨
  (r≤8 ∧ s≤7 ∧ 15*b.length+15*u.length+29*n≤L+122) ∨
  (r≤9 ∧ s≤8 ∧ 23*b.length+22*u.length+44*n≤L+215) ∨
  (r≤10 ∧ s≤9 ∧ 38*b.length+29*u.length+66*n≤L+368)

theorem twoWords {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u : List α) (L : ℕ) (pay : TwoWords M b u L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤L := by
  simp only [TwoWords] at pay
  rcases pay with ⟨r,s,h⟩|⟨r,s,h⟩|⟨r,s,h⟩|⟨r,s,h⟩
  · obtain ⟨w,hw,wl⟩:=SevenFrontier.sevenSix M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=eightEarly M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=nineEarly M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=tenEarly M hs ge b u r s
    exact ⟨w,hw,by omega⟩

def Rest : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    13 ≤ Fintype.card Q → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card Q) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card Q)^2 + 9 * p.length ≤ 3 * (Fintype.card Q - 1)^2 →
      ¬ ∃ x y z : Q, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ (univ.image (fun q => M.step q a)).card) →
    (∀ v : List α, 12*v.length + 11*Fintype.card Q - 34 ≤ (Fintype.card Q - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α,
      (19 * v.length + 18 * Fintype.card Q ≤ (Fintype.card Q - 1)^2 + 67 →
        7 ≤ (univ.image (fun q => M.evalFrom q v)).card) ∧
      (30 * v.length + 29 * Fintype.card Q ≤ (Fintype.card Q - 1)^2 + 130 →
        8 ≤ (univ.image (fun q => M.evalFrom q v)).card) ∧
      (45 * v.length + 44 * Fintype.card Q ≤ (Fintype.card Q - 1)^2 + 227 →
        9 ≤ (univ.image (fun q => M.evalFrom q v)).card) ∧
      (67 * v.length + 66 * Fintype.card Q ≤ (Fintype.card Q - 1)^2 + 391 →
        10 ≤ (univ.image (fun q => M.evalFrom q v)).card) ∧
      (96 * v.length + 95 * Fintype.card Q ≤ (Fintype.card Q - 1)^2 + 629 →
        11 ≤ (univ.image (fun q => M.evalFrom q v)).card)) →
    (∀ a : α,
      (21≤Fintype.card Q → 8≤(univ.image (fun q => M.step q a)).card) ∧
      (35≤Fintype.card Q → 9≤(univ.image (fun q => M.step q a)).card) ∧
      (53≤Fintype.card Q → 10≤(univ.image (fun q => M.step q a)).card) ∧
      (78≤Fintype.card Q → 11≤(univ.image (fun q => M.step q a)).card)) →
    (∀ b u : List α, ¬TwoWords M b u ((Fintype.card Q-1)^2)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

theorem reduce (h : Rest) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro α Q inst dec M ge hs reach pairs low three seven five old
  by_contra slow
  apply slow
  refine h M ge hs reach pairs low three seven five old ?_ ?_
  · intro a
    refine ⟨?_,?_,?_,?_⟩
    · intro n; by_contra! r
      exact slow (RankSevenFromTwentyOne.square M hs a (by omega) n)
    · intro n; by_contra! r
      exact slow (eightSquare M hs a (by omega) n)
    · intro n; by_contra! r
      exact slow (nineSquare M hs a (by omega) n)
    · intro n; by_contra! r
      exact slow (tenSquare M hs a (by omega) n)
  · exact fun b u pay => slow (twoWords M hs (by omega) b u _ pay)

theorem oldPrices : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α Q inst dec M ge hs v L pay
  rcases pay with ⟨r,h⟩|⟨r,h⟩|⟨r,h⟩|⟨r,h⟩|⟨r,h⟩
  · obtain ⟨w,hw,wl⟩:=LowWord.Reuse.six M hs (by omega) v r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=LowWord.Reuse.seven M hs (by omega) v r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=LowWord.Reuse.eight M hs (by omega) v r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=LowWord.Reuse.nine M hs (by omega) v r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=LowWord.Reuse.ten M hs (by omega) v r
    exact ⟨w,hw,by omega⟩

theorem parent (h : Rest) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.main oldPrices (reduce h)

#print axioms twoWords
#print axioms reduce
#print axioms parent
end LongReturns.NewFrontier
