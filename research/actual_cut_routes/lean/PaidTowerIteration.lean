import FirstPaidCut

/-! A local phase oracle is iterated by a single deterministic choice
function. The first-cut theorem receives the resulting finite tower
without assuming it is globally supplied. -/
namespace PaidTowerIteration
open Finset SaturatedRows CoarsePaid PaidPartition
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q)

def Complete (U : ℕ) := ∀p q : R,paidRel M (Subtype.val : R → Q) U p q

def equalWidth (U width : ℕ) := ∀p : R,
  (univ.filter fun k : R => paidRel M (Subtype.val : R → Q) U k p).card=width

structure Move where
  value : ℕ
  ordinary : ℕ
  width : ℕ
  extra : Bool

def legal (good : ℕ → ℕ → Prop) (K special i U : ℕ) (m : Move) :=
  good (i+1) m.value ∧ m.ordinary*2^i≤K ∧ 2^i ≤ m.width ∧
  m.value ≤ U+m.ordinary+(if m.extra then special else 0) ∧
  (m.extra=true → equalWidth M R U m.width)

theorem iterate (v : List A) (entry : ∀q,M.evalFrom q v∈R) (L K special : ℕ)
    (good : ℕ → ℕ → Prop) (start : good 0 0) (terminal : ∀U,good L U → Complete M R U)
    (advance : ∀i<L,∀U,good i U → ∃m,legal M R good K special i U m) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+2*R.card*K+2*R.card*special := by
  classical
  let witness (i U : ℕ) : Move:=if h : ∃m,legal M R good K special i U m then h.choose else ⟨U,0,0,false⟩
  have law (i U : ℕ) (lt : i<L) (ok : good i U) : legal M R good K special i U (witness i U) := by
    have win:=advance i lt U ok
    simp only [witness,dif_pos win]
    exact win.choose_spec
  let series : ℕ → ℕ:=Nat.rec 0 (fun i U => (witness i U).value)
  have next (i : ℕ) : series (i+1)=(witness i (series i)).value:=rfl
  have all (i : ℕ) (le : i≤L) : good i (series i) :=by
    induction i with
    | zero => exact start
    | succ i ih => exact (law i _ (by omega) (ih (by omega))).1
  let m (i : ℕ):=witness i (series i)
  have localLaw (i : ℕ) (hi : i∈range L) : legal M R good K special i (series i) (m i) :=
    law _ _ (mem_range.mp hi) (all _ (mem_range.mp hi).le)
  exact FirstPaidCut.reset M R v entry L K special series (fun i => (m i).ordinary) (fun i => (m i).width)
    (fun i => (m i).extra) rfl (fun i hi => (localLaw i hi).2.1) (fun i hi => (localLaw i hi).2.2.1)
    (fun i hi => (localLaw i hi).2.2.2.1) (fun i hi => (localLaw i hi).2.2.2.2) (terminal _ (all L le_rfl))

#print axioms iterate
end PaidTowerIteration
