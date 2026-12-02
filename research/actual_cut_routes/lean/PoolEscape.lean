import PoolRows

/-! A positive word exits a forbidden set of labels after no more moves
than the number of forbidden labels. -/
namespace PoolEscape
open Finset PoolRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {I : Type*} [Fintype I] [DecidableEq I]

def CanExit {α Q : Type*} (M : DFA α Q) (e : I → Q) (O : Finset I) (C : ℕ) : Prop :=
  ∀ i∈O,∀ K : Finset I,¬O⊆K → ∃ p : Equiv.Perm I,Row M e p (K.card*C) ∧ p i∉K

theorem ofReach {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set (Equiv.Perm I))
    (C : ℕ) (raw : ∀ g∈A,Row M e g C) (O : Finset I)
    (reach : ∀ i∈O,∀ j∈O,j∈MulAction.orbit (Subgroup.closure A) i) : CanExit M e O C := by
  classical
  intro i hi K out
  obtain ⟨j,hj,miss⟩ := not_subset.mp out
  obtain ⟨g,gj⟩ := reach i hi j hj
  change g.val i=j at gj
  obtain ⟨v,act⟩ := positive A i g
  obtain ⟨w,away,wl⟩ := short_exit (action A i) i K ⟨v,by rw [act,gj];exact miss⟩
  obtain ⟨p,equal,u,ul,ru⟩ := realize M e A C raw i w
  exact ⟨p,⟨u,ul.trans (Nat.mul_le_mul_right _ wl),ru⟩,(equal i) ▸ away⟩

end PoolEscape
