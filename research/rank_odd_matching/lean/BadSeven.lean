import GeneralSign

/-! The exceptional obstruction only needs regularity and distinct
closed neighbourhoods on seven vertices. -/
namespace LongReturns.Seven56
open Finset

variable {I : Type}

open scoped Classical in
noncomputable def nbr (R : I→I→Prop) (X : Finset I) (i : I) : Finset I :=
  X.filter (fun t => R i t)

def Bad (R : I→I→Prop) (X : Finset I) : Prop :=
  X.card=7 ∧ (∀ i∈X,(nbr R X i).card=3) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X, t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

#print axioms Bad
end LongReturns.Seven56
