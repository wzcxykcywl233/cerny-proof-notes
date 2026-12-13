import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Pair costs for low-rank words and a rank-eleven letter from 74 states

H1 prices one, two or three words, including letter corollaries at ranks 12–14.
H2 and H3 give five sufficient letter-rank conditions, with a sharper budget
on 34 states. H4 is the residual strongly connected case, still open.
Each row P q r x y c requires n ≥ q and rank b ≤ r. The second word
can be supplied independently, or obtained by one more rank drop.
The predicate pair k C requires a collision within C letters in every k-set.
Based on sections 51–57 of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    let n := Fintype.card Q
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let pair := fun (k C : ℕ) => ∀ e : Fin k → Q, Function.Injective e →
      ∃ i j, i≠j ∧ ∃ w : List α, w.length≤C ∧ M.evalFrom (e i) w=M.evalFrom (e j) w
    let reset := fun L : ℕ => ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤L
    M.IsSynchronizing →
    (∀ (b u : List α) (L : ℕ),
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
    reset L) ∧
    (∀ a : α, let r := (univ.image (fun q => M.step q a)).card
      ((r≤12 ∧ 143≤n) ∨ (r≤13 ∧ 207≤n) ∨ (r≤14 ∧ 281≤n)) → reset ((n-1)^2)) ∧
    (∀ b u z : List α, 11≤n → rank b≤11 → rank u≤10 → rank z≤9 →
      reset (41*b.length+21*u.length+6*z.length+67*n-351) ∧
      ∀ E, pair 9 E → reset (28*b.length+8*u.length+6*z.length+41*n+13*E-130)) ∧
    (∀ b u : List α, 11≤n → rank b≤11 → rank u≤10 → ∀ C, pair 10 C →
      reset (41*b.length+14*u.length+54*n+19*C-234))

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
    r≤11 → 74≤n →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (n-1)^2

def H4 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    let n := Fintype.card Q
    let B := (n-1)^2
    let rnk := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let pair := fun (k C : ℕ) => ∀ e : Fin k → Q, Function.Injective e →
      ∃ i j, i≠j ∧ ∃ w : List α, w.length≤C ∧ M.evalFrom (e i) w=M.evalFrom (e j) w
    13≤n → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w=y) → ¬pair 2 n →
    (∀ p : List α, 2*n^2+9*p.length≤3*B →
      ¬∃ x y z : Q, ∀ q, M.evalFrom q p=x ∨ M.evalFrom q p=y ∨ M.evalFrom q p=z) →
    (∀ v : List α, 12*v.length+11*n-34≤B → 6≤rnk v) →
    (∀ a : α, let r := (univ.image (fun q => M.step q a)).card
      7≤r ∧ (20≤n → 8≤r) ∧ (31≤n → 9≤r) ∧ (47≤n → 10≤r) ∧ (67≤n → 11≤r) ∧
      (74≤n → 12≤r) ∧ (143≤n → 13≤r) ∧ (207≤n → 14≤r) ∧ (281≤n → 15≤r)) →
    (∀ b u : List α,
    let P := fun (q r x y c : ℕ) => q≤n ∧ rnk b≤r ∧
      ((rnk u<r ∧ x*b.length+y*u.length+(x+y-1)*n≤B+c) ∨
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
    (∀ b u : List α, rnk b≤11 → rnk u≤10 →
      (∀ C, pair 10 C → B+234<41*b.length+14*u.length+54*n+19*C) ∧
      ∀ z : List α, rnk z≤9 →
        B+351<41*b.length+21*u.length+6*z.length+67*n ∧
        ∀ E, pair 9 E → B+130<28*b.length+8*u.length+6*z.length+41*n+13*E) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤B

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro allPrices letter eleven rest α Q inst dec M n hs reach pairs low three seven _ five
  obtain ⟨words,higher,triple,ten⟩ := allPrices M hs
  by_contra slow
  apply slow
  refine rest M n hs reach ?_ three five ?_ ?_ ?_
  · intro fast
    apply pairs
    intro x y
    by_cases eq : x=y
    · exact ⟨[],by simp [eq],by simp⟩
    let e : Fin 2 → Q := ![x,y]
    have ei : Function.Injective e := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [e,eq,Ne.symm eq]
    obtain ⟨i,j,ne,w,wl,hit⟩:=fast e ei
    refine ⟨w,?_,wl⟩
    fin_cases i <;> fin_cases j <;> simp [e] at ne hit <;> first | exact hit | exact hit.symm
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
    refine ⟨seven a,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
      exact slow (higher a (Or.inl ⟨by omega,ge⟩))
    · intro ge; by_contra! small
      exact slow (higher a (Or.inr (Or.inl ⟨by omega,ge⟩)))
    · intro ge; by_contra! small
      exact slow (higher a (Or.inr (Or.inr ⟨by omega,ge⟩)))
  · exact fun b u pay => slow (words b u _ pay)
  · intro b u rb ru
    constructor
    · intro C p
      obtain ⟨w,hw,wl⟩:=ten b u (by omega) rb ru C p
      by_contra! small
      exact slow ⟨w,hw,by omega⟩
    intro z rz
    obtain ⟨⟨w,hw,wl⟩,nine⟩:=triple b u z (by omega) rb ru rz
    constructor
    · by_contra! small
      exact slow ⟨w,hw,by omega⟩
    intro E p
    obtain ⟨v,hv,vl⟩:=nine E p
    by_contra! small
    exact slow ⟨v,hv,by omega⟩

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
