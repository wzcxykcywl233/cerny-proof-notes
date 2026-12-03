import NearJoint
import NearFixedMass
import SaturatedSources

/-! For any positive still-bijective return depth, the number of
source fibres on which any original letter is ambiguous is at most
twice the joint loss of dimension. The estimate does not count letters. -/
namespace NearSources
open Finset Module SaturatedRows SaturatedLayers SaturatedSources NearJoint
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

theorem lower (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (singles : ∀ a : A,Function.Bijective (ret M e c [a])) :
    (ambiguous M e c base).card≤2*finrank ℚ (restricted M c).range := by
  classical
  let S:=ambiguous M e c base
  let sm:=seed e c base
  have obs (i : ↥S) : ∃ q : Q,c q=i.val ∧ ∃ b : A,c (M.step q b)≠c (M.step (sm i.val) b) :=
    (mem_filter.mp i.property).2
  choose x color trigger changed using obs
  let p (a : A) := control M e c base a (singles a)
  let g (a : A) (i : I) := if h : i∈S then (p a).symm (c (M.step (x ⟨i,h⟩) a)) else i
  let E:=push (Subtype.val : ↥S → I)
  let D:=push x-push (fun i : ↥S => sm i.val)
  have belongs (z : Row ↥S) : D z∈(push c).ker := by
    change push c (push x z-push (fun i : ↥S => sm i.val) z)=0
    rw [map_sub,comp,comp,sub_eq_zero]
    have eq : c ∘ x = c ∘ (fun i : ↥S => sm i.val) := funext fun i => (color i).trans (seeded e c base i.val).symm
    rw [eq]
  let D' := D.codRestrict (push c).ker belongs
  let J := (restricted M c).comp D'
  let W := J.ker.map E
  have inj : Function.Injective E := Finsupp.mapDomain_injective Subtype.val_injective
  have dim:= (Submodule.equivMapOfInjective E inj J.ker).finrank_eq
  have outside : ∀ z∈W,∀ i∉S,z i=0 := by
    rintro _ ⟨z,_,rfl⟩ i hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j,rfl⟩;exact hi j.property
  have fixed : ∀ a,∀ z∈W,push (g a) z=z := by
    rintro a _ ⟨z,hz,rfl⟩
    have eq := congrFun (show J z=0 from hz) a
    change push (fun q => c (M.step q a)) (push x z-push (fun i : ↥S => sm i.val) z)=0 at eq
    rw [map_sub,comp,comp,sub_eq_zero] at eq
    have obsEq:=congrArg (push (fun i => (p a).symm i)) eq
    rw [comp,comp] at obsEq
    change push (g a) (push (Subtype.val : ↥S → I) z)=push Subtype.val z
    rw [comp]
    have lhs : g a ∘ (Subtype.val : ↥S → I) = (fun i => (p a).symm i) ∘ (fun q => c (M.step q a)) ∘ x := by
      funext i;simp [g,i.property]
    have rhs : (fun i => (p a).symm i) ∘ (fun q => c (M.step q a)) ∘ (fun i : ↥S => sm i.val) = Subtype.val := by
      funext i;exact (p a).symm_apply_apply i.val
    rw [lhs];exact obsEq.trans (congrArg (fun f : ↥S → I => push f z) rhs)
  have moved : ∀ i∈S,∃ a,g a i≠i := by
    intro i hi
    let j : ↥S:=⟨i,hi⟩
    refine ⟨trigger j,?_⟩
    intro eq;apply changed j
    have inv : (p (trigger j)).symm (c (M.step (x j) (trigger j)))=i := by simpa [g,hi,j] using eq
    exact (p (trigger j)).symm_apply_eq.mp inv
  have twice:=NearFixedMass.twice S g W outside fixed moved
  have count:=J.finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self,Fintype.card_coe] at count
  have upper:=Submodule.finrank_mono (LinearMap.range_comp_le_range D' (restricted M c))
  change finrank ℚ J.range≤finrank ℚ (restricted M c).range at upper
  change finrank ℚ J.ker=finrank ℚ W at dim
  change S.card≤_
  omega

theorem exceptional (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (base : Function.Bijective (c ∘ e)) :
    (ambiguous M e c base).card+2*(d-1)≤2*(Fintype.card Q-Fintype.card I) := by
  have bounding:=bound M e c onto d dp short late
  have low:=lower M e c base (fun a => (Finite.injective_iff_bijective).mp (short [a] (by simp;omega)))
  omega

#print axioms exceptional
end NearSources
