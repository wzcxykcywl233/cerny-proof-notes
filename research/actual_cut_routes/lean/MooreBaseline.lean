import FirstCoarseLoss

/-! Each quiet suffix acts by a permutation on the physical baseline
colours, even if it collapses points inside a core block. -/
namespace MooreBaseline
open Finset Module SaturatedRows MooreUnit CoarseReverseBudget FirstCoarseLoss PhysicalOrbitPrice UniformPhaseData
variable {Q I B A : Type*} [Fintype I] [Fintype Q] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → B)

theorem onto_of_mass (f g : I → B) (base : Function.Surjective g) (mass : tally f=tally g) : Function.Surjective f:=by
  classical
  intro b;by_contra! miss
  have zero:=read_empty f b miss
  rw [mass] at zero
  obtain ⟨k,hk⟩:=base b
  have read : tally g b=((univ.filter fun j => g j=b).card : ℚ):=by
    simp [tally,Finsupp.finsetSum_apply,atom,Finsupp.single_apply]
  have pos : 0<(univ.filter fun j => g j=b).card:=card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  rw [read] at zero;exact (Nat.ne_of_gt pos) (by exact_mod_cast zero)

theorem factorPerm (f g : I → B) (onto : Function.Surjective f) (all : Function.Surjective g)
    (respect : ∀i k,f i=f k → g i=g k) : ∃p : Equiv.Perm B,∀i,g i=p (f i) := by
  let p (b : B):=g (Function.surjInv onto b)
  have act (i : I) : g i=p (f i):=respect i _ (Function.rightInverse_surjInv onto _).symm
  have sur : Function.Surjective p:=by intro b;obtain ⟨i,rfl⟩:=all b;exact ⟨f i,(act i).symm⟩
  exact ⟨Equiv.ofBijective p (Finite.surjective_iff_bijective.mp sur),act⟩

theorem suffixes (onto : Function.Surjective E) (base : Function.Bijective (c ∘ e)) (L : ℕ)
    (safe : ∀u : List A,u.length ≤ L → quiet M e (E ∘ c) E u) :
    ∀u : List A,u.length ≤ L → ∃p : Equiv.Perm B,∀i,ret M e (E ∘ c) u i=p (E (c (e i))) :=by
  let col:=E ∘ c
  let f:=col ∘ e
  have all : Function.Surjective f:=onto.comp base.surjective
  obtain ⟨b,at0⟩:=factorPerm E f onto all (safe [] (by simp)).2
  intro u hu
  let g:=ret M e col u
  have cur:=safe u hu
  have sur:=onto_of_mass g f all cur.1
  obtain ⟨p,hp⟩:=factorPerm E g onto sur cur.2
  refine ⟨b.symm.trans p,?_⟩
  intro i;change g i=p (b.symm (f i));rw [at0,b.symm_apply_apply,hp]

theorem signedSource {W : Type*} (base : W → Equiv.Perm B) (x y : W → B) (s t : B)
    (w : W) (nonzero : atom (x w)-atom (base w s)≠0)
    (eq : atom (x w)-atom (base w s)=atom (y w)-atom (base w t)) : s=t :=by
  classical
  apply (base w).injective
  by_contra apart
  have miss : x w≠base w s:=fun h => nonzero (by rw [h,sub_self])
  have eval:=congrArg (fun v : Row B => v (base w s)) eq
  simp only [Finsupp.sub_apply,atom,Finsupp.single_apply] at eval
  split_ifs at eval <;> simp_all <;> norm_num at eval

#print axioms suffixes
#print axioms signedSource
end MooreBaseline
