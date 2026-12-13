import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Matching estimates for low-rank words and letters

H1 prices one, two or three words, including letter corollaries at ranks 12–14.
H2 and H3 give five sufficient letter-rank conditions, with a sharper budget
on 34 states. H4 is the residual strongly connected case, still open.
Each row P q r x y c requires n ≥ q and rank b ≤ r. The second word
can be supplied independently, or obtained by one more rank drop.
Based on sections 51–56 of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ (b u : List α) (L : ℕ),
    let n := Fintype.card Q
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let P := fun (q r x y c : ℕ) => q≤n ∧ rank b≤r ∧
      ((rank u<r ∧ x*b.length+y*u.length+(x+y-1)*n≤L+c) ∨
       (x+2*y)*b.length+(x+2*y-1)*n≤L+c+y*(r-1))
    (P 6 6 7 5 32 ∨ P 7 7 7 10 54 ∨ P 8 8 16 12 111 ∨
     P 9 9 20 20 184 ∨ P 10 10 36 25 330 ∨ P 11 11 47 36 505 ∨
     P 6 6 6 6 32 ∨ P 8 8 15 13 111 ∨ P 10 10 35 26 330 ∨
     P 7 7 8 9 54 ∨ P 8 8 14 12 101 ∨ P 9 9 18 18 152 ∨
     P 10 10 28 26 281 ∨ P 11 11 41 35 423 ∨ P 12 12 60 51 737 ∨
     P 13 13 91 64 1105 ∨ P 14 14 130 89 1789 ∨ P 9 8 16 10 91 ∨
     P 11 10 31 23 260 ∨ P 13 12 65 46 692 ∨ P 15 14 136 83 1723 ∨
     P 11 10 34 21 257 ∨ P 13 12 71 42 700 ∨ P 15 14 145 77 1747 ∨
     P 11 10 33 21 260 ∨ P 11 10 36 19 257 ∨ P 11 11 41 33 405 ∨
     P 13 12 66 41 654 ∨ P 13 13 83 65 1056 ∨ P 15 14 138 75 1654) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L) ∧
  (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ a : α,
    let n := Fintype.card Q
    let r := (univ.image (fun q => M.step q a)).card
    ((r≤12 ∧ 143≤n) ∨ (r≤13 ∧ 207≤n) ∨ (r≤14 ∧ 281≤n)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (n-1)^2) ∧
  (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ b u z : List α,
    let n := Fintype.card Q
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    11≤n → rank b≤11 → rank u≤10 → rank z≤9 →
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length+351≤41*b.length+21*u.length+6*z.length+67*n)

def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ a : α,
    let n := Fintype.card Q
    let r := (univ.image (fun q => M.step q a)).card
    ((r≤7 ∧ 20≤n) ∨ (r≤8 ∧ 31≤n) ∨ (r≤9 ∧ 47≤n) ∨ (r≤10 ∧ 67≤n)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (if n=34 ∧ r≤8 then 1030 else (n-1)^2)

def H3 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ a : α,
    let n := Fintype.card Q
    let r := (univ.image (fun q => M.step q a)).card
    r≤11 → 79≤n →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (n-1)^2

def H4 : Prop :=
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
      (79≤n → 12≤lr a) ∧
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
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro allPrices letter eleven rest α Q inst dec M n hs reach pairs low three seven _ five
  obtain ⟨words,higher,triple⟩ := allPrices
  by_contra slow
  apply slow
  refine rest M n hs reach pairs low three seven five ?_ ?_ ?_
  · intro a
    have no := mt (letter M hs a) (by
      rintro ⟨w,hw,wl⟩
      apply slow
      refine ⟨w,hw,?_⟩
      split at wl
      · rename_i e
        rw [e.1]
        exact wl.trans (by decide)
      · exact wl)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro ge; by_contra! small
      exact no (Or.inl ⟨by omega, ge⟩)
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inl ⟨by omega, ge⟩))
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inr (Or.inl ⟨by omega, ge⟩)))
    · intro ge; by_contra! small
      exact no (Or.inr (Or.inr (Or.inr ⟨by omega, ge⟩)))
    · intro ge; by_contra! small
      exact slow (eleven M hs a (by omega) ge)
    · intro ge; by_contra! small
      exact slow (higher M hs a (Or.inl ⟨by omega,ge⟩))
    · intro ge; by_contra! small
      exact slow (higher M hs a (Or.inr (Or.inl ⟨by omega,ge⟩)))
    · intro ge; by_contra! small
      exact slow (higher M hs a (Or.inr (Or.inr ⟨by omega,ge⟩)))
  · exact fun b u pay => slow (words M hs b u _ pay)
  · intro b u z rb ru rz
    obtain ⟨w,hw,wl⟩ := triple M hs b u z (by omega) rb ru rz
    by_contra! small
    exact slow ⟨w,hw,by omega⟩

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
