import CoreEpoch

/-! Quantitative core descent for the joint reset cost of whole configurations.
Tuple coordinates may repeat. A single original suffix must reset all of them. -/
namespace SupportEpoch
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

variable {α Q S V A : Type*}

/-- A cheap configuration has one word equalizing all of its coordinates. -/
def Cheap (M : DFA α Q) (B : ℕ) (x : A → Q) : Prop :=
  ∃ w : List α, w.length ≤ B ∧ ∀ i j, M.evalFrom (x i) w = M.evalFrom (x j) w

/-- Only injectivity of endomorphisms is needed on a relation of any arity. -/
def Core (E : (A → V) → Prop) : Prop :=
  ∀ m : V → V, (∀ x, E x → E (m ∘ x)) → Function.Injective m

theorem no_return [Fintype Q] [Fintype V] (M : DFA α Q) (hs : M.IsSynchronizing)
    (w : List α) (rep : S → Q) (label : Q → S) (labels : Function.Surjective label)
    (entry : ∀ x, M.evalFrom x w = rep (label x))
    (E : (A → V) → Prop) (core : Core E) (nv : 2 ≤ Fintype.card V)
    (B : ℕ) (ret : S → V) (onto : Function.Surjective ret)
    (maps : ∀ (x : A → S), ¬ Cheap M B (rep ∘ x) → E (ret ∘ x)) :
    ¬ ∃ copy : V → S, ∀ (x : A → V), E x →
      ¬ Cheap M (B + w.length + (Fintype.card Q - Fintype.card V + 1)) (rep ∘ copy ∘ x) := by
  rintro ⟨copy, preserves⟩
  obtain ⟨u, hu, bad⟩ := short_fiber_collision M hs (ret ∘ label) (onto.comp labels) (rep ∘ copy) nv
  apply bad
  apply core
  intro x hx
  let state (a : A) := label (M.evalFrom (rep (copy (x a))) u)
  apply maps state
  rintro ⟨v, hv, collapse⟩
  apply preserves x hx
  refine ⟨u ++ w ++ v, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro i j
    simpa only [Function.comp_apply, DFA.evalFrom_of_append, entry, state] using collapse i j

end SupportEpoch
