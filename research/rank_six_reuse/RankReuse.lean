import MatchCore

/-!
# Reusing earlier images in the rank-six through rank-ten estimates

Supplement to section 52. This file uses the matching theorem and the
four-point finish of the preceding sections. Every prefix and every
returned witness is a word in the original alphabet.
-/
namespace LongReturns.LowWord.Reuse
open Finset ChromaticFive

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
private theorem relax {M : DFA α Q} {k B C : ℕ} (p : PairIn M k B) (le : B ≤ C) :
    PairIn M k C := by
  intro e he
  obtain ⟨i, j, ne, w, wl, h⟩ := p e he
  exact ⟨i, j, ne, w, wl.trans le, h⟩

/-- A word of rank at most k gives an initial price on every k-set. -/
theorem start (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    PairIn M k (b.length + (Fintype.card Q - (k - 1))) := by
  obtain ⟨e, _, c, entry⟩ := label M b k hi rank
  have p := ChromaticFourTail.step M hs lo e b c entry id 0
    (fun i j h => by change i = j at h; subst j; exact Cheap.refl _ _ _)
  exact relax p (by omega)

/-- The word used to pay this step may be any earlier word with a
sufficiently small image. Its actual rank may be below the cap. -/
theorem reuse (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r s : ℕ) (lo : 2 ≤ k) (size : k ≤ Fintype.card Q)
    (upper : r ≤ 2*k) (save₁ : s ≤ k-1) (save₂ : r+s ≤ 2*k+1)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ r)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B + b.length + (Fintype.card Q - s)) := by
  let m := (univ.image (fun q => M.evalFrom q b)).card
  change m ≤ r at rank
  by_cases small : m ≤ k
  · exact relax (start M hs b k lo size small) (by omega)
  have p := matched M hs b k m lo (by omega) (by omega) rfl B next
  exact relax p (by omega)

/-- Extend the actual prefix. If a step has already been skipped by a
larger rank drop, the empty suffix is allowed. -/
private theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 19*b.length + 18*Fintype.card Q - 67 := by
  have p6 := start M hs b 6 (by decide) ge rank
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 b rank
  have p5 := reuse M hs b 5 6 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 6 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs b 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 30*b.length + 29*Fintype.card Q - 130 := by
  have p7 := start M hs b 7 (by decide) ge rank
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 b rank
  have p6 := reuse M hs b 6 7 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 7 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 8) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 45*b.length + 44*Fintype.card Q - 227 := by
  have p8 := start M hs b 8 (by decide) ge rank
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 b rank
  have p7 := reuse M hs b 7 8 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 9) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 67*b.length + 66*Fintype.card Q - 391 := by
  have p9 := start M hs b 9 (by decide) ge rank
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 b rank
  have p8 := reuse M hs b 8 9 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 9 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem nineLetter (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 63 ≤ Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card ≤ 9) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨w, hw, wl⟩ := nine M hs (by omega) [a] rank
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ge
  simp only [List.length_singleton, hj] at wl ⊢
  rw [show 63+j-1 = j+62 by omega, show (j+62)^2 = j*j+124*j+3844 by ring]
  exact ⟨w, hw, by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 10) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 96*b.length + 95*Fintype.card Q - 629 := by
  have p10 := start M hs b 10 (by decide) ge rank
  obtain ⟨u9, l9, r9⟩ := advance M 10 _ p10 b rank
  have p9 := reuse M hs b 9 10 8 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 u9 r9
  have p8 := reuse M hs b 8 10 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem tenLetter (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 92 ≤ Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card ≤ 10) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨w, hw, wl⟩ := ten M hs (by omega) [a] rank
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ge
  simp only [List.length_singleton, hj] at wl ⊢
  rw [show 92+j-1 = j+91 by omega, show (j+91)^2 = j*j+182*j+8281 by ring]
  exact ⟨w, hw, by omega⟩

#print axioms start
#print axioms reuse
#print axioms six
#print axioms seven
#print axioms eight
#print axioms nine
#print axioms nineLetter
#print axioms ten
#print axioms tenLetter
end LongReturns.LowWord.Reuse
