import Mathlib

/-!
# Where a rank-six letter can occur in a shortest word

A supplement to section 51, independent of the OMA namespace. In
'LongReturns.ThirteenOdd.necessary', instantiate I with Fin 6, e and c
with the returned labels, d with v.length and early with its minimality
witness. All lengths count original letters.
-/

namespace CernyShortest
open Finset

variable {α Q I : Type*} [Fintype Q] [DecidableEq Q] [Finite I]
  (M : DFA α Q) (a : α) (e : I → Q) (c : Q → I) (d : ℕ)

def states (w : List α) : Finset Q := univ.image (fun q => M.evalFrom q w)

variable (entry : ∀ q, M.step q a = e (c q))
  (early : ∀ u : List α, u.length < d →
    Function.Injective (fun i => c (M.evalFrom (e i) u)))

include entry early

/-- The short prefix can be deleted before the first occurrence of a. -/
theorem dropPrefix (x y : List α) (short : x.length < d) :
    states M (x ++ a :: y) = states M (a :: y) := by
  ext z
  simp only [states, mem_image, mem_univ, true_and, DFA.evalFrom_of_append, DFA.evalFrom_cons]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨M.evalFrom q x, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective (early x short) (c q)
    change c (M.evalFrom (e i) x) = c q at hi
    exact ⟨e i, by rw [entry, entry q, hi]⟩

omit [Finite I] in
/-- A short suffix acts injectively on every subset of the letter image. -/
theorem suffix (x y : List α) (short : y.length < d) :
    (states M (x ++ a :: y)).card = (states M (x ++ [a])).card := by
  have eq : states M (x ++ a :: y) =
      (states M (x ++ [a])).image (fun q => M.evalFrom q y) := by
    simp only [states, image_image, Function.comp_def, DFA.evalFrom_of_append,
      DFA.evalFrom_cons, DFA.evalFrom_nil]
  rw [eq]
  apply card_image_iff.mpr
  intro p hp q hq hpq
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  obtain ⟨v, _, rfl⟩ := mem_image.mp hq
  simp only [DFA.evalFrom_of_append, DFA.evalFrom_cons, DFA.evalFrom_nil, entry] at hpq ⊢
  exact congrArg e (early y short (congrArg c hpq))

/-- In a shortest word with at most r images, any internal a has at least
d letters on either side. This applies also to shortest reset words. -/
theorem position (r : ℕ) (x y : List α)
    (hit : (states M (x ++ a :: y)).card ≤ r)
    (minimal : ∀ w : List α, (states M w).card ≤ r → (x ++ a :: y).length ≤ w.length) :
    (x = [] ∨ d ≤ x.length) ∧ (y = [] ∨ d ≤ y.length) := by
  constructor
  · by_cases h : x.length < d
    · rw [dropPrefix M a e c d entry early x y h] at hit
      have b := minimal (a :: y) hit
      simp only [List.length_append, List.length_cons] at b
      exact Or.inl (List.length_eq_zero_iff.mp (by omega))
    · exact Or.inr (le_of_not_gt h)
  · by_cases h : y.length < d
    · rw [suffix M a e c d entry early x y h] at hit
      have b := minimal (x ++ [a]) hit
      simp only [List.length_append, List.length_cons, List.length_nil] at b
      exact Or.inl (List.length_eq_zero_iff.mp (by omega))
    · exact Or.inr (le_of_not_gt h)

/-- For d ≥ 6 and a shortest four-point word of length at most 12,
every occurrence of a is at an endpoint. -/
theorem endpoint (x y : List α) (late : 6 ≤ d) (budget : (x ++ a :: y).length ≤ 12)
    (hit : (states M (x ++ a :: y)).card ≤ 4)
    (minimal : ∀ w : List α, (states M w).card ≤ 4 → (x ++ a :: y).length ≤ w.length) :
    x = [] ∨ y = [] := by
  obtain ⟨hx, hy⟩ := position M a e c d entry early 4 x y hit minimal
  rcases hx with h | h
  · exact Or.inl h
  rcases hy with k | k
  · exact Or.inr k
  simp only [List.length_append, List.length_cons] at budget
  omega

#print axioms dropPrefix
#print axioms suffix
#print axioms position
#print axioms endpoint
end CernyShortest
