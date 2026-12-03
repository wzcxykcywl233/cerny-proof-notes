import ChromaticFive

/-! Quantitative descent of the homomorphism type of the hard-pair graph on a word image. -/
namespace CoreEpoch

open ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

variable {α Q S V : Type*}

/-- A graph core uses only the condition that its endomorphisms are injective. -/
def RigidEndomorphisms (E : V → V → Prop) : Prop :=
  ∀ p : V → V, (∀ x y, E x y → E (p x) (p y)) → Function.Injective p

/-- The hard graph is the complement, including the exclusion of the diagonal,
of pairs merging within the indicated original-word budget. -/
def Hard (M : DFA α Q) (rep : S → Q) (B : ℕ) (i j : S) : Prop :=
  ¬ Cheap M B (rep i) (rep j)

theorem no_return [Fintype Q] [Fintype V]
    (M : DFA α Q) (hs : M.IsSynchronizing)
    (w : List α) (rep : S → Q) (label : Q → S)
    (entry : ∀ x, M.evalFrom x w = rep (label x))
    (labels : Function.Surjective label)
    (E : V → V → Prop) (core : RigidEndomorphisms E)
    (nv : 2 ≤ Fintype.card V) (B : ℕ) (ret : S → V)
    (onto : Function.Surjective ret)
    (maps : ∀ i j, Hard M rep B i j → E (ret i) (ret j)) :
    ¬ ∃ copy : V → S, ∀ i j, E i j →
      Hard M rep (B + w.length + (Fintype.card Q - Fintype.card V + 1)) (copy i) (copy j) := by
  rintro ⟨copy, edges⟩
  obtain ⟨u, hu, bad⟩ := short_fiber_collision M hs (ret ∘ label)
    (onto.comp labels) (rep ∘ copy) nv
  apply bad
  apply core
  intro x y xy
  apply maps
  rintro ⟨z, hz, hit⟩
  apply edges x y xy
  refine ⟨u ++ w ++ z, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [Function.comp_apply, DFA.evalFrom_of_append, entry] using hit

/-- A proper surjective coloring of the hard graph makes each physical k-set
compressible within one further Pin step. The image can have arbitrary size. -/
theorem color_step [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (w : List α) (rep : S → Q) (label : Q → S) (entry : ∀ x, M.evalFrom x w = rep (label x))
    (labels : Function.Surjective label) (k : ℕ) (hk : 2 ≤ k) (B : ℕ)
    (col : S → Fin k) (onto : Function.Surjective col)
    (proper : ∀ i j, Hard M rep B i j → col i ≠ col j) :
    PairIn M k (B + w.length + (Fintype.card Q - k + 1)) := by
  intro s _
  obtain ⟨v, hv, bad⟩ := short_fiber_collision M hs (col ∘ label) (onto.comp labels) s (by simpa)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i, j, eq, ne⟩ := bad
  have cheap : Cheap M B (rep (label (M.evalFrom (s i) v))) (rep (label (M.evalFrom (s j) v))) := by
    by_contra hard
    exact proper _ _ hard eq
  obtain ⟨z, hz, hit⟩ := cheap
  refine ⟨i, j, ne, v ++ w ++ z, ?_, ?_⟩
  · simp only [List.length_append]
    simp at hv
    omega
  · simpa only [DFA.evalFrom_of_append, entry] using hit

end CoreEpoch
