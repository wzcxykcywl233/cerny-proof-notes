import MooreBaseline
/-! Joint suffix observations, their exact dimension over the rationals,
and a bound on the physical Moore quotient from its nonzero signatures. -/
namespace PhysicalMooreTypes
open scoped Classical
open Finset Module SaturatedRows MooreUnit MoorePhysical PhysicalOrbitPrice
variable {A Q I B : Type*} [Fintype Q] [Fintype I] [Fintype B]
variable (M : DFA A Q) (col : Q → B)

noncomputable def joint (j : ℕ) : Row Q →ₗ[ℚ] (Window A j → Row B):=LinearMap.pi fun u => see M col u.val
noncomputable def delta (j : ℕ) := (joint M col j).comp (hidden M col 0).subtype
noncomputable abbrev V (j : ℕ):=LinearMap.range (delta M col j)

theorem dimension (j : ℕ) : finrank ℚ (V M col j)=finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j) :=by
  have ker : (delta M col j).ker=(hidden M col j).comap (hidden M col 0).subtype:=by
    ext x;constructor
    · intro h u hu
      exact congrFun (show delta M col j x=0 from h) (⟨u,hu⟩ : Window A j)
    · intro h;apply LinearMap.mem_ker.mpr;funext u;exact h u.val u.property
  have dims:=(delta M col j).finrank_range_add_finrank_ker
  rw [ker,(Submodule.comapSubtypeEquivOfLe (hidden_anti M col (Nat.zero_le j))).finrank_eq] at dims
  change finrank ℚ (delta M col j).range=_
  omega

noncomputable def test (j : ℕ) (u : Window A j) : V M col j →ₗ[ℚ] Row B:=
  (LinearMap.proj u).comp (V M col j).subtype

theorem separates (j : ℕ) (x y : V M col j) (agree : ∀u,test M col j u x=test M col j u y) : x=y :=
  Subtype.ext (funext agree)

variable (e : I → Q)
theorem representatives (base : Function.Surjective (col ∘ e)) (j : ℕ)
    (acts : ∀u : Window A j,∃p : Equiv.Perm B,∀i,ret M e col u.val i=p (col (e i))) :
    ∃(sig : Pt M col j → V M col j) (key : Pt M col j → B) (basePerm : Window A j → Equiv.Perm B)
      (output : Pt M col j → Window A j → B),
      (∀x u,test M col j u (sig x)=atom (output x u)-atom (basePerm u (key x))) ∧
      (∀x y,key x=key y → sig x=sig y → x=y) :=by
  classical
  choose perm hp using acts
  let rep (x : Pt M col j):=Quotient.out x
  let key (x : Pt M col j):=col (rep x)
  let anchor (x : Pt M col j):=e (Function.surjInv base (key x))
  have color (x) : col (anchor x)=key x:=Function.rightInverse_surjInv base _
  let rowAt (x : Pt M col j):=atom (rep x)-atom (anchor x)
  have h0 (x : Pt M col j) : rowAt x∈hidden M col 0 :=by
    rw [CoarseReverseBudget.zeroHidden]
    change push col (atom (rep x)-atom (anchor x))=0
    rw [map_sub,push_atom,push_atom,color];exact sub_self _
  let sig (x : Pt M col j) : V M col j:=(delta M col j).rangeRestrict ⟨rowAt x,h0 x⟩
  let out (x : Pt M col j) (u : Window A j):=col (M.evalFrom (rep x) u.val)
  have observed (x : Pt M col j) (u : Window A j) : test M col j u (sig x)=atom (out x u)-atom (perm u (key x)):=by
    have baseAction:=hp u (Function.surjInv base (key x))
    change push (fun q => col (M.evalFrom q u.val)) (atom (rep x)-atom (anchor x))=_
    rw [map_sub,push_atom,push_atom]
    have val : col (M.evalFrom (anchor x) u.val)=perm u (key x):=baseAction.trans (congrArg (perm u) (color x))
    rw [val]
  refine ⟨sig,key,perm,out,observed,?_⟩
  intro x y same eq
  have byWord (u : Window A j) : out x u=out y u:=by
    have val:=congrArg (test M col j u) eq
    rw [observed,observed,same,sub_left_inj] at val
    by_contra ne
    have bad:=congrArg (fun z : Row B => z (out x u)) val
    simp [atom,ne,Ne.symm ne] at bad
  have back : proj M col j (rep x)=proj M col j (rep y):=Quotient.sound (fun u hu => byWord ⟨u,hu⟩)
  simpa [proj,rep,Quotient.out_eq] using back

theorem types (j : ℕ) (sig : Pt M col j → V M col j) (key : Pt M col j → B)
    (base : Window A j → Equiv.Perm B) (out : Pt M col j → Window A j → B)
    (root : ∀x u,test M col j u (sig x)=atom (out x u)-atom (base u (key x)))
    (ident : ∀x y,key x=key y → sig x=sig y → x=y) :
    Nat.card (Pt M col j) ≤ Fintype.card B +
      ((univ.image sig).erase 0).card :=by
  classical
  let off:=(univ : Finset (Pt M col j)).filter fun x => sig x≠0
  let on:=(univ : Finset (Pt M col j)).filter fun x => sig x=0
  have inject0 : Set.InjOn key on:=by
    intro x hx y hy ke
    exact ident x y ke (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
  have small : on.card ≤ Fintype.card B :=by
    rw [←card_image_of_injOn inject0];exact card_le_univ _
  have inject1 : Set.InjOn sig off:=by
    intro x hx y hy eq
    have nz : sig x≠0:=(mem_filter.mp hx).2
    have hit : ∃u,test M col j u (sig x)≠0:=by
      by_contra! no;exact nz (separates M col j _ _ (fun u => (no u).trans (map_zero _).symm))
    obtain ⟨u,nonzero⟩:=hit
    rw [root] at nonzero
    have tags:=congrArg (test M col j u) eq
    rw [root,root] at tags
    exact ident x y (MooreBaseline.signedSource base (out x) (out y) _ _ u nonzero tags) eq
  have big : off.card ≤ ((univ.image sig).erase 0).card:=by
    rw [←card_image_of_injOn inject1]
    apply card_le_card
    intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2,mem_image_of_mem sig (mem_univ _)⟩
  have both : on.card+off.card=Fintype.card (Pt M col j):=by
    simpa [on,off] using card_filter_add_card_filter_not (s:=(univ : Finset (Pt M col j))) (p:=fun x => sig x=0)
  rw [Nat.card_eq_fintype_card];omega

#print axioms dimension
#print axioms representatives
#print axioms types
end PhysicalMooreTypes
