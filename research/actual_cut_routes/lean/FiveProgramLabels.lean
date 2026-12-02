import FiveProgram

/-! Recover an arbitrary singular row of a specified multiplicity vector
by permuting the inputs of the sorted row. -/
namespace FiveProgramLabels
open FiveProgram WeightedFiveCheck
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem canonical_degree (w : Fin 125) : degreeList (readRow (canonical w.val))=weights[w.val]! := by
  revert w
  decide +kernel
theorem cheap_at (c : FiveFamilyCover.I) (i : J) :
    readRow (cheapRow c.val) i=FiveFamilyCover.act c i := by
  revert c i
  decide +kernel
theorem gate_at (wi : Fin 125) (c : FiveFamilyCover.I) (i : J) :
    readRow (gate wi c.val) i=readRow (canonical wi) (FiveFamilyCover.act c i) := by
  have lc : i.val<(cheapRow c.val).length := by
    have five (k : FiveFamilyCover.I) : (cheapRow k.val).length=5 := by revert k;decide
    rw [five];exact i.isLt
  have val' (j : FiveFamilyCover.I) (k : J) : (cheapRow j.val)[k.val]! = (FiveFamilyCover.act j k).val := by
    revert j k;decide
  let f (x : Nat) := (canonical wi)[x]!
  have lm : i.val<((cheapRow c.val).map f).length := by simpa only [List.length_map] using lc
  have vi := val' c i
  rw [getElem!_pos (cheapRow c.val) i.val lc] at vi
  apply Fin.ext
  change (((cheapRow c.val).map f)[i.val]!)%5=(canonical wi)[(FiveFamilyCover.act c i).val]!%5
  rw [getElem!_pos ((cheapRow c.val).map f) i.val lm,List.getElem_map,vi]
theorem describe (s : J→J) (wi : Fin 125) (deg : weights[wi.val]! =degreeList s) :
    ∃ p : FiveFamilyCover.I, ∀ i,s i=readRow (gate wi p.val) i := by
  classical
  let a := readRow (canonical wi.val)
  have dc : degreeList s=degreeList a := deg.symm.trans (canonical_degree wi).symm
  have same (t : J) : degree s t=degree a t := by
    have h := congrArg (fun xs : List Nat => xs[t.val]!) dc
    fin_cases t <;> simpa [degreeList] using h
  have card (t : J) : Fintype.card {i // s i=t}=Fintype.card {i // a i=t} := by
    simpa [degree,Fintype.card_subtype] using same t
  let E (t : J) := Fintype.equivOfCardEq (card t)
  let ρ : Equiv.Perm J := (Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv a))
  have eq (i : J) : a (ρ i)=s i := (E (s i) ⟨i,rfl⟩).property
  obtain ⟨p,hp⟩ := FiveFamilyCover.all_perms ρ ρ.injective
  exact ⟨p,fun i => by rw [gate_at,hp];exact (eq i).symm⟩
#print axioms describe
end FiveProgramLabels
