import PaidFibreKernel
import PaidPartition

/-! A first coarse failure producing a two-block defect or a zero
coarse defect with a real split supplies one paid cross-block arrow,
even when the return is singular on the core. -/
namespace CoarsePhysicalSeed
open Finset SaturatedRows CoarsePaid PaidBlockWalk PaidPartition PaidFibreKernel
variable {A I C Q : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (E : I → C)

noncomputable def defect (g : I → I) : Row I:=tally g-tally id

theorem actual (z : List A) (g : I → I) (real : ∀i,M.evalFrom (e i) z=e (g i)) :
    diff M e z=push e (defect g) := by
  have same : row M e z=(fun i => e (g i)):=funext real
  simp only [diff,defect,map_sub,push_tally,same,Function.id_def]

theorem inCore (z : List A) (g : I → I) (real : ∀i,M.evalFrom (e i) z=e (g i)) : Within M (Set.range e) z := by
  rintro _ ⟨i,rfl⟩;exact ⟨g i,(real i).symm⟩

theorem nonzero (onto : Function.Surjective E) (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (z : List A) (g : I → I) (real : ∀i,M.evalFrom (e i) z=e (g i))
    (i k : I) (s : ℚ) (pos : 0<s) (shape : push E (defect g)=s • (atom (E i)-atom (E k))) :
    roots M e (max L z.length) i k := by
  let U:=max L z.length
  have candidate : Paid M e (Set.range e) U (push e (defect g)):=by
    rw [←actual M e z g real]
    exact .word z (le_max_right _ _) (inCore M e z g real)
  have scaled : Paid M e (Set.range e) U (push e (s⁻¹ • defect g)):=by
    rw [map_smul]
    exact .scale _ (inv_nonneg.mpr pos.le) candidate
  apply signedRoot M e E onto U (fun b => increase M e (le_max_left _ _) (old b)) i k _ scaled
  simp [shape,smul_smul,ne_of_gt pos]

theorem balanced (onto : Function.Surjective E) (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (z : List A) (g : I → I) (real : ∀i,M.evalFrom (e i) z=e (g i))
    (zero : push E (defect g)=0) (i k : I) (same : E i=E k) :
    roots M e (L+z.length) (g i) (g k) := by
  have back:=kernel M e E onto L old (-(defect g)) (by rw [map_neg,zero,neg_zero])
  have actualBack : Paid M e (Set.range e) L (-(diff M e z)):=by
    simpa only [map_neg,←actual M e z g real] using back
  have oldPair:=old (E i) i (by simp) k (by simp [same])
  have moved:=CoarsePaid.transport z (inCore M e z g real) actualBack oldPair
  simpa only [roots,map_sub,push_atom,real] using moved

theorem coarse (onto : Function.Surjective E) (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (z : List A) (g : I → I) (real : ∀i,M.evalFrom (e i) z=e (g i))
    (witness :
      (∃(i k : I) (s : ℚ),E i≠E k ∧ 0<s ∧ push E (defect g)=s • (atom (E i)-atom (E k))) ∨
      (push E (defect g)=0 ∧ ∃i k,E i=E k ∧ E (g i)≠E (g k))) :
    ∃i k,E i≠E k ∧ roots M e (L+z.length) i k := by
  rcases witness with ⟨i,k,s,apart,pos,shape⟩ | ⟨zero,i,k,same,split⟩
  · exact ⟨i,k,apart,CoarsePaid.mono (nonzero M e E onto L old z g real i k s pos shape) (max_le (by omega) (by omega))⟩
  · exact ⟨_,_,split,balanced M e E onto L old z g real zero i k same⟩

#print axioms nonzero
#print axioms balanced
#print axioms coarse
end CoarsePhysicalSeed
