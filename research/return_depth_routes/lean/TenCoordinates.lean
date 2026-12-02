import TenMoves

/-! Split any ten-state carrier into five specified representatives and their
complement, and transport deterministic inputs without changing their words. -/
namespace TenCoordinates
open TenMoves Finset

def slot (i : I) : Point := ⟨5+i.val,by omega⟩
@[simp] theorem extend_slot (t : I → I) (i : I) : extend t (slot i)=t i := by
  simp [extend,slot]
theorem split_point (q : Point) : (∃ i, q=reps i) ∨ (∃ i, q=slot i) := by
  by_cases h : q.val<5
  · exact Or.inl ⟨⟨q.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨q.val-5,by omega⟩,Fin.ext (by simp [slot];omega)⟩

/-- Physical chart with five chosen representatives in its first five slots. -/
theorem physical {Q : Type*} [Fintype Q] (n : Fintype.card Q=10)
    (r : I → Q) (inj : Function.Injective r) :
    ∃ U : Point ≃ Q, ∀ i, U (reps i)=r i := by
  classical
  let S := Set.range r
  let L : I ≃ S := Equiv.ofInjective r inj
  let K := Equiv.Set.sumCompl S
  have count := Fintype.card_congr K
  rw [Fintype.card_sum,←Fintype.card_congr L, n] at count
  change 5+Fintype.card (Sᶜ : Set Q)=10 at count
  have rhs : Fintype.card (Sᶜ : Set Q)=5 := by omega
  let R := (Fintype.equivFinOfCardEq rhs).symm
  let U : Point ≃ Q := (finSumFinEquiv (m:=5) (n:=5)).symm.trans ((L.sumCongr R).trans K)
  refine ⟨U,fun i => ?_⟩
  have rep : reps i = finSumFinEquiv (Sum.inl i : I ⊕ I) := rfl
  rw [rep]
  simp only [U,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
  rfl

/-- Change representative and extra-slot labels independently. -/
def relabel (L R : Equiv.Perm I) : Equiv.Perm Point :=
  (finSumFinEquiv (m:=5) (n:=5)).symm.trans ((L.sumCongr R).trans finSumFinEquiv)

@[simp] theorem relabel_rep (L R : Equiv.Perm I) (i : I) : relabel L R (reps i)=reps (L i) := by
  change relabel L R (finSumFinEquiv (Sum.inl i : I ⊕ I))=_
  simp [relabel];rfl
@[simp] theorem relabel_slot (L R : Equiv.Perm I) (i : I) : relabel L R (slot i)=slot (R i) := by
  change relabel L R (finSumFinEquiv (Sum.inr i : I ⊕ I))=_
  simp [relabel];rfl

theorem relabel_blocks (t c : I → I) (L R : Equiv.Perm I) (h : ∀ i, L (t i)=c (R i))
    (q : Point) : extend c (relabel L R q)=L (extend t q) := by
  rcases split_point q with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp
  · simp [h]

/-- Pullback of a table through a state bijection. -/
def table {α Q T : Type*} (M : DFA α Q) (U : T ≃ Q) : DFA α T where
  start := U.symm M.start
  step q a := U.symm (M.step (U q) a)
  accept := U ⁻¹' M.accept

@[simp] theorem eval_table {α Q T : Type*} (M : DFA α Q) (U : T ≃ Q) (q : T) (w : List α) :
    U ((table M U).evalFrom q w)=M.evalFrom (U q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons,table] using ih ((table M U).step q a)

theorem reset_table {α Q T : Type*} (M : DFA α Q) (U : T ≃ Q) (w : List α) :
    (table M U).IsSynchronizingWord w ↔ M.IsSynchronizingWord w := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨U q,fun p => by simpa using (eval_table M U (U.symm p) w).symm.trans (congrArg U (h _))⟩
  · rintro ⟨q,h⟩
    exact ⟨U.symm q,fun p => U.injective (by rw [eval_table,h,Equiv.apply_symm_apply])⟩

#print axioms physical
#print axioms relabel_blocks
#print axioms reset_table
end TenCoordinates
