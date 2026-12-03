import ConditionalUniformReset
import DeepPointConnection

/-! Strong physical connectivity removes the top-orbit input whenever
two top-depth disjoint packets would exceed the non-core state budget. -/
namespace StrongUniformReset
open Finset SaturatedRows PhysicalOrbitPrice UniformPhaseData
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q) (c : Q → ↑R)
local notation "inc" => (Subtype.val : R → Q)

theorem table (D special : ℕ) (Dpos : 0<D) (v : List A)
    (sc : ∀p q : Q,∃u : List A,M.evalFrom p u=q) (large : Fintype.card Q-R.card<2*D)
    (decoder : ∀q,inc (c q)=M.evalFrom q v) (allow : D+v.length ≤ special)
    (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (data : ∀S : Setoid ↑R,(¬∀i j,S.r i j) → (∃k,∀p,(univ.filter fun i => S.r i p).card=k) →
      invariant M inc c (Quotient.mk S) D → coarseSource M inc (Quotient.mk S) special) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*R.card*(3*(Fintype.card Q-R.card)+3*R.card*(v.length+1))+2*R.card*special := by
  have entry (q : Q) : M.evalFrom q v∈R:=(decoder q) ▸ (c q).property
  exact ConditionalUniformReset.table M R c D special Dpos v entry decoder allow perms
    (DeepPointConnection.deep M inc c sc Subtype.val_injective D (by simpa using large)) data

#print axioms table
end StrongUniformReset
