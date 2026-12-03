import CanonicalEpoch

/-! Whole reset word from physical short permutations and oriented coarse
first-break witnesses on equal invariant partitions. No tower, target
choices, or paid certificates are inputs. -/
namespace ConditionalUniformReset
open Finset SaturatedRows CoarsePaid PaidBlockWalk PhysicalOrbitPrice BlockOrbitGraph
open UniformPhaseData PaidTowerIteration CanonicalEpoch
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q)
local notation "inc" => (Subtype.val : R → Q)
variable (c : Q → ↑R)

theorem paidClasses (D special : ℕ) (Dpos : 0<D) (v : List A) (entry : ∀q,M.evalFrom q v∈R)
    (decoder : ∀q,inc (c q)=M.evalFrom q v) (allow : D+v.length≤ special)
    (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (connected : ∀x y,name M inc c (id : ↑R → ↑R) D x=name M inc c id D y)
    (data : Raw M R c D special) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*R.card*(3*(Fintype.card Q-R.card)+3*R.card*(v.length+1))+2*R.card*special := by
  have has : R.Nonempty:=⟨M.evalFrom M.start v,entry M.start⟩
  exact iterate M R v entry (R.card+1) _ special (Good M R c D)
    (start M R c D perms connected) (fun U good => endAt M R c D U has good)
    (fun i _ U good => advance M R c D special Dpos v has decoder allow perms data i U good)

/-- Every input mentions the original table, the chosen entrance and its
raw kernel labels, or a finite partition of these labels. -/
theorem table (D special : ℕ) (Dpos : 0<D) (v : List A) (entry : ∀q,M.evalFrom q v∈R)
    (decoder : ∀q,inc (c q)=M.evalFrom q v) (allow : D+v.length≤ special)
    (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (connected : ∀x y,name M inc c (id : ↑R → ↑R) D x=name M inc c id D y)
    (data : ∀S : Setoid ↑R,(¬∀i j,S.r i j) → (∃k,∀p,(univ.filter fun i => S.r i p).card=k) →
      invariant M inc c (Quotient.mk S) D → coarseSource M inc (Quotient.mk S) special) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*R.card*(3*(Fintype.card Q-R.card)+3*R.card*(v.length+1))+2*R.card*special := by
  apply paidClasses M R c D special Dpos v entry decoder allow perms connected
  intro U many equal inv
  exact data (PaidPartition.partition M inc U) many equal inv

#print axioms table
end ConditionalUniformReset
