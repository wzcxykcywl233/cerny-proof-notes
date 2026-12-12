import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Short words and low-rank letters in the high-rank branch

H1 prices a single word. H2 prices two independent words of adjacent
ranks. H3 treats a letter with a small image at four thresholds, with
no connectivity assumption. H4 is the remaining strongly connected case.
Based on sections 52 and 53 of cerny-proof-notes by @wzcxykcywl233.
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
    M.IsSynchronizing → 10 ≤ Fintype.card Q →
    ∀ (b u : List α) (L : ℕ),
    (((univ.image (fun q => M.evalFrom q b)).card ≤ 7 ∧ (univ.image (fun q => M.evalFrom q u)).card ≤ 6 ∧
       8*b.length + 11*u.length + 18*Fintype.card Q ≤ L + 64) ∨
     ((univ.image (fun q => M.evalFrom q b)).card ≤ 8 ∧ (univ.image (fun q => M.evalFrom q u)).card ≤ 7 ∧
       15*b.length + 15*u.length + 29*Fintype.card Q ≤ L + 122) ∨
     ((univ.image (fun q => M.evalFrom q b)).card ≤ 9 ∧ (univ.image (fun q => M.evalFrom q u)).card ≤ 8 ∧
       23*b.length + 22*u.length + 44*Fintype.card Q ≤ L + 215) ∨
     ((univ.image (fun q => M.evalFrom q b)).card ≤ 10 ∧ (univ.image (fun q => M.evalFrom q u)).card ≤ 9 ∧
       38*b.length + 29*u.length + 66*Fintype.card Q ≤ L + 368)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L

def H3 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ a : α,
    (((univ.image (fun q => M.step q a)).card ≤ 7 ∧ 21 ≤ Fintype.card Q) ∨
     ((univ.image (fun q => M.step q a)).card ≤ 8 ∧ 35 ≤ Fintype.card Q) ∨
     ((univ.image (fun q => M.step q a)).card ≤ 9 ∧ 52 ≤ Fintype.card Q) ∨
     ((univ.image (fun q => M.step q a)).card ≤ 10 ∧ 77 ≤ Fintype.card Q)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2

def H4 : Prop :=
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
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro bound joint letter rest α Q inst dec M n hs reach pairs low three seven _ five
  by_contra slow
  apply slow
  refine rest M n hs reach pairs low three seven five ?_ ?_ ?_
  · intro v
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
  · intro a
    have no := mt (letter M hs a) slow
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ge; by_contra! small
      exact no (Or.inl ⟨by omega, ge⟩)
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inl ⟨by omega, ge⟩))
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inr (Or.inl ⟨by omega, ge⟩)))
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inr (Or.inr ⟨by omega, ge⟩)))
  · exact fun b u => mt (joint M hs (by omega) b u _) slow

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
