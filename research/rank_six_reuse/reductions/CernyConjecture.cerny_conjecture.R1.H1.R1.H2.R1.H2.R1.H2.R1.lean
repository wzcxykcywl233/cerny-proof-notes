import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# A filter by the cost of short words of ranks six through ten

H1 is a uniform reset bound for arbitrary synchronizing tables. H2 asks
for the remaining strongly connected case in which every cheap entrance
is absent. For single letters the new costs exclude ranks at most seven,
eight, nine and ten from 28, 42, 63 and 92 states respectively.
Based on section 52 of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    10 ≤ Fintype.card Q → M.IsSynchronizing →
    ∀ (v : List α) (L : ℕ),
    (((univ.image (fun q => M.evalFrom q v)).card ≤ 6 ∧
       19 * v.length + 18 * Fintype.card Q ≤ L + 67) ∨
     ((univ.image (fun q => M.evalFrom q v)).card ≤ 7 ∧
       30 * v.length + 29 * Fintype.card Q ≤ L + 130) ∨
     ((univ.image (fun q => M.evalFrom q v)).card ≤ 8 ∧
       45 * v.length + 44 * Fintype.card Q ≤ L + 227) ∨
     ((univ.image (fun q => M.evalFrom q v)).card ≤ 9 ∧
       67 * v.length + 66 * Fintype.card Q ≤ L + 391) ∨
     ((univ.image (fun q => M.evalFrom q v)).card ≤ 10 ∧
       96 * v.length + 95 * Fintype.card Q ≤ L + 629)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L

def H2 : Prop :=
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
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro bound rest α Q inst dec M n hs reach pairs low three seven _ five
  by_contra slow
  apply slow
  refine rest M n hs reach pairs low three seven five ?_
  intro v
  have no := mt (bound M (by omega) hs v ((Fintype.card Q - 1)^2)) slow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pay
    by_contra! small
    exact no (Or.inl ⟨(by omega), pay⟩)
  · intro pay
    by_contra! small
    exact no (Or.inr (Or.inl ⟨(by omega), pay⟩))
  · intro pay
    by_contra! small
    exact no (Or.inr (Or.inr (Or.inl ⟨(by omega), pay⟩)))
  · intro pay
    by_contra! small
    exact no (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by omega), pay⟩))))
  · intro pay
    by_contra! small
    exact no (Or.inr (Or.inr (Or.inr (Or.inr (⟨(by omega), pay⟩)))))

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
