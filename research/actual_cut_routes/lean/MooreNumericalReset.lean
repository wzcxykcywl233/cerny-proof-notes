import MooreThresholdCore
/-! Explicit numeric deep-return criterion for a strongly connected
synchronizing physical DFA. There is no coarse-source or type-count
assumption in this endpoint. -/
namespace MooreNumericalReset
open Finset Module SaturatedRows MooreUnit MoorePhysical CoarseReverseBudget FirstCoarseLoss
open UniformPhaseData PhysicalOrbitPrice
open scoped Classical
variable {A I Q B : Type*} [Fintype Q] [Fintype I] [Fintype B]

theorem cutoff (D η : ℕ) (large : 2^(2*η+1)-η-1<D+1) :
    ∀p ≤ 2*η,2*(2^p-1)+η+1<D+1+p :=by
  let cap (p : ℕ):=2*(2^p-1)
  refine MooreThresholdCore.finance cap ?_ η D ?_
  · intro p;dsimp [cap];rw [pow_succ];have pos : 0<2^p:=pow_pos (by decide) _;omega
  · dsimp [cap];rw [pow_succ] at large;have pos : 0<2^(2*η):=pow_pos (by decide) _;omega

theorem coarse (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → B)
    (sync : M.IsSynchronizing) (inj : Function.Injective e) (onto : Function.Surjective E) (many : ∃p q,E p≠E q)
    (D : ℕ) (perm : ∀u : Window A D,Function.Injective (ret M e c u.val)) (inv : invariant M e c E D)
    (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v)
    (room : Fintype.card Q-Fintype.card I-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-Fintype.card I-D; 2^(2*η+1)-η-1<D+1) :
    coarseSource M e E (Fintype.card Q-Fintype.card I+1+v.length) :=by
  have base : Function.Bijective (c ∘ e):=Finite.injective_iff_bijective.mp (perm ⟨[],by simp⟩)
  apply MooreThresholdCore.raw M e c E sync inj onto many D perm inv v decoder room (fun p => 2*(2^p-1))
    (fun j steps => MooreGroupedCard.count M (E ∘ c) e (onto.comp base.2) j steps)
  exact cutoff D _ large

theorem table [DecidableEq Q] (M : DFA A Q) (R : Finset Q) (c : Q → ↑R) (D : ℕ) (v : List A)
    (sc : ∀p q : Q,∃u : List A,M.evalFrom p u=q) (sync : M.IsSynchronizing)
    (decoder : ∀q,((c q : R) : Q)=M.evalFrom q v)
    (perms : ∀u : Window A D,Function.Injective (ret M (Subtype.val : R → Q) c u.val))
    (room : Fintype.card Q-R.card-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-R.card-D; 2^(2*η+1)-η-1<D+1) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*R.card*(3*(Fintype.card Q-R.card)+3*R.card*(v.length+1))+
      2*R.card*(Fintype.card Q-R.card+1+v.length) :=by
  classical
  have into (q : Q) : M.evalFrom q v∈R:=(decoder q) ▸ (c q).property
  by_cases r2 : R.card≤1
  · exact ⟨v,⟨_,fun q => (card_le_one.mp r2) _ (into q) _ (into M.start)⟩,by omega⟩
  have many : Nontrivial ↑R:=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe];omega)
  have first:=FirstCoarseLoss.bounded M (Subtype.val : R → Q) c (id : ↑R → ↑R) sync Subtype.val_injective
    Function.surjective_id (show ∃p q : ↑R,id p≠id q from exists_pair_ne ↑R) D perms
    (fun u _ _ eq => congrArg (ret M Subtype.val c u.val) eq)
  obtain ⟨w,late,upper,_⟩:=first
  rw [Fintype.card_coe] at upper
  apply StrongUniformReset.table M R c D _ (by omega) v sc (by omega) decoder (by omega) perms
  intro S nontrivial _ inv
  have two : ∃i k,Quotient.mk S i≠Quotient.mk S k:=by
    by_contra! all;exact nontrivial (fun i k => Quotient.exact (all i k))
  have done:=coarse M (Subtype.val : R → Q) c (Quotient.mk S) sync Subtype.val_injective
    Quotient.mk_surjective two D perms inv v decoder (by rw [Fintype.card_coe];exact room)
    (by dsimp only;rw [Fintype.card_coe];exact large)
  rwa [Fintype.card_coe] at done

#print axioms coarse
#print axioms table
end MooreNumericalReset
