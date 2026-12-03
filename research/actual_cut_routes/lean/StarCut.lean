import Mathlib
import FormalConjecturesForMathlib.Computability.DFA

/-! Counts are taken on indices of the original representatives. Several such
indices may currently occupy the same physical state. -/
namespace StarCut
open Finset
variable {I J Q α : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def pre (f : I → J) (S : Finset J) : Finset I := univ.filter fun i => f i ∈ S

omit [Fintype J] in
/-- A nonloop in a one-sided star certifies strict growth for each cut it enters. -/
theorem gain (f g : I → J) (i : I) (S : Finset J)
    (star : (∀ j, f j ≠ g j → f j = f i) ∨ (∀ j, f j ≠ g j → g j = g i))
    (outside : f i ∉ S) (inside : g i ∈ S) : (pre f S).card < (pre g S).card := by
  classical
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j hj
    have old : f j ∈ S := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases eq : f j = g j
    · simpa [←eq] using old
    rcases star with tail | head
    · exact (outside ((tail j eq) ▸ old)).elim
    · simpa [head j eq] using inside
  · intro back
    apply outside
    have good : i ∈ pre g S := mem_filter.mpr ⟨mem_univ _,inside⟩
    rw [←back] at good
    exact (mem_filter.mp good).2

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- A star on a single raw image remains a star after identifying colours and
restricting to the actual occupied states, even if the occupation repeats. -/
theorem project (U : Set Q) (x : I → Q) (sub : ∀ i, x i ∈ U) (p n : Q → J)
    (star : (∃ j,∀ q∈U,p q≠n q → p q=j) ∨ (∃ j,∀ q∈U,p q≠n q → n q=j))
    {B : Type*} (block : J → B) (i : I) (cross : block (p (x i))≠block (n (x i))) :
    (∀ j, block (p (x j))≠block (n (x j)) → block (p (x j))=block (p (x i))) ∨
    (∀ j, block (p (x j))≠block (n (x j)) → block (n (x j))=block (n (x i))) := by
  have ne (j : I) (h : block (p (x j))≠block (n (x j))) : p (x j)≠n (x j) :=
    fun eq => h (congrArg block eq)
  rcases star with ⟨_,tail⟩ | ⟨_,head⟩
  · exact Or.inl fun j hj => congrArg block ((tail _ (sub j) (ne _ hj)).trans (tail _ (sub _) (ne _ cross)).symm)
  · exact Or.inr fun j hj => congrArg block ((head _ (sub j) (ne _ hj)).trans (head _ (sub _) (ne _ cross)).symm)

#print axioms gain
#print axioms project
end StarCut