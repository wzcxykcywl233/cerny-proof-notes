import UniformPhaseData

/-! In a strongly connected physical table two distinct return orbits at
depth D force at least 2D non-core physical states. -/
namespace DeepPointConnection
open Finset SaturatedRows PhysicalOrbitLayers PhysicalOrbitPrice BlockOrbitGraph
variable {A I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

theorem carries {j D : ℕ} (le : j≤D) (i k : I) (same : label M e c j i=label M e c j k) :
    name M e c (id : I → I) D i=name M e c id D k := by
  have h : Relation.EqvGen (orbitRel M e c j) i k:=Quotient.exact same
  clear same
  induction h with
  | rel i k edge =>
    obtain ⟨u,len,rfl⟩:=edge
    exact (stable M e c (id : I → I) D ⟨u,len.trans le⟩ i).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem deep (sc : ∀p q : Q,∃u : List A,M.evalFrom p u=q) (inj : Function.Injective e)
    (D : ℕ) (large : Fintype.card Q-Fintype.card I<2*D) :
    ∀i k,name M e c (id : I → I) D i=name M e c id D k := by
  classical
  intro i k
  by_contra different
  have each (j : ℕ) (jd : j<D) : 2≤(shell M e j).card :=by
    have ne : label M e c (j+1) i≠label M e c (j+1) k:=fun h => different (carries M e c (by omega) i k h)
    let O:=orbit M e c (j+1)
    let _ : Fintype O:=Fintype.ofFinite _
    have two : Nontrivial O:=⟨⟨_,_,ne⟩⟩
    have many : 1<orbitCount M e c (j+1):=by
      rw [orbitCount,Nat.card_eq_fintype_card];exact Fintype.one_lt_card_iff_nontrivial.mpr two
    exact many.trans_le (PhysicalOrbitLayers.charge M e c sc j many)
  have bound:=BlockMenuCutoff.physicalPrefix M e inj 2 D each
  omega

#print axioms deep
end DeepPointConnection
