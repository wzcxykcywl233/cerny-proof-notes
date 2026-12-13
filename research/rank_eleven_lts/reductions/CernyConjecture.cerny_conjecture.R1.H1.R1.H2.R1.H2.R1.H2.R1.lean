import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# A reduction using odd cycles and two independent low-rank words

H1 prices single words and pairs using odd-size collision costs.
H2 and H3 give five sufficient letter-rank conditions, with a sharper budget
on 34 states. H4 is the residual strongly connected case, still open.
Based on sections 51–55 of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ (b : List α) (L : ℕ),
    let n := Fintype.card Q
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    ((6≤n ∧ rank b≤6 ∧ 17*b.length+16*n≤L+57) ∨
     (7≤n ∧ rank b≤7 ∧ 27*b.length+26*n≤L+114) ∨
     (8≤n ∧ rank b≤8 ∧ 40*b.length+39*n≤L+195) ∨
     (9≤n ∧ rank b≤9 ∧ 60*b.length+59*n≤L+344) ∨
     (10≤n ∧ rank b≤10 ∧ 86*b.length+85*n≤L+555) ∨
     (11≤n ∧ rank b≤11 ∧ 119*b.length+118*n≤L+865)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L) ∧
  (∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → ∀ (b u : List α) (L : ℕ),
    let n := Fintype.card Q
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    ((6≤n ∧ rank b≤6 ∧ rank u≤5 ∧ 7*b.length+5*u.length+11*n≤L+32) ∨
     (7≤n ∧ rank b≤7 ∧ rank u≤6 ∧ 7*b.length+10*u.length+16*n≤L+54) ∨
     (8≤n ∧ rank b≤8 ∧ rank u≤7 ∧ 16*b.length+12*u.length+27*n≤L+111) ∨
     (9≤n ∧ rank b≤9 ∧ rank u≤8 ∧ 20*b.length+20*u.length+39*n≤L+184) ∨
     (10≤n ∧ rank b≤10 ∧ rank u≤9 ∧ 36*b.length+25*u.length+60*n≤L+330) ∨
     (11≤n ∧ rank b≤11 ∧ rank u≤10 ∧ 47*b.length+36*u.length+82*n≤L+505) ∨
     (6≤n ∧ rank b≤6 ∧ rank u≤5 ∧ 6*b.length+6*u.length+11*n≤L+32) ∨
     (8≤n ∧ rank b≤8 ∧ rank u≤7 ∧ 15*b.length+13*u.length+27*n≤L+111) ∨
     (10≤n ∧ rank b≤10 ∧ rank u≤9 ∧ 35*b.length+26*u.length+60*n≤L+330)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L)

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
    r≤11 → 89≤n →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (n-1)^2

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
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro words letter eleven rest α Q inst dec M n hs reach pairs low three seven _ five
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
    refine ⟨?_,?_,?_,?_,?_⟩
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
  · intro b pay
    apply slow
    apply words.1 M hs b ((Fintype.card Q-1)^2)
    rcases pay with h | h | h | h | h | h
    · exact Or.inl ⟨by omega,h⟩
    · exact Or.inr (Or.inl ⟨by omega,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,h⟩)))))
  · intro b u pay
    apply slow
    apply words.2 M hs b u ((Fintype.card Q-1)^2)
    rcases pay with h | h | h | h | h | h | h | h | h
    · exact Or.inl ⟨by omega,h⟩
    · exact Or.inr (Or.inl ⟨by omega,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,h⟩))))))))

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
