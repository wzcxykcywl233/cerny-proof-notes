import ThickOrbitLayers
import BlockOrbitPrice

/-! Coherent raw packets of size h convert the actual global shells into
an e/h price allowance on a multivalued block graph. -/
namespace BlockShellBudget
open Finset SaturatedRows PhysicalOrbitLayers PhysicalOrbitPrice BlockOrbitGraph MarkedPrices
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

def coherent (B h : ℕ) := ∀ i,∃ D : Finset I,h≤D.card ∧ ∀ k∈D,E k=E i ∧
    ∀ v : Window A B,E (ret M e c v.val k)=E (ret M e c v.val i)

theorem exit {O : Type*} (F : C → O) (B : ℕ) (o : O) (init : ∃ x,F x=o)
    (far : ∃ y,F y≠o)
    (conn : ∀x y,∃ v : List (Letter E A B),(table M e c E B).evalFrom x v=y) :
    ∃ (i : I) (u : List A),u.length≤B ∧ F (E i)=o ∧ F (E (ret M e c u i))≠o := by
  by_contra! safe
  obtain ⟨x,hx⟩:=init
  obtain ⟨y,hy⟩:=far
  obtain ⟨v,hit⟩:=conn x y
  have stays (u : List (Letter E A B)) (b : C) (start : F b=o) :
      F ((table M e c E B).evalFrom b u)=o := by
    induction u generalizing b with
    | nil => exact start
    | cons a u ih =>
      apply ih
      apply safe (a.2.val b) a.1.val a.1.property
      rw [a.2.property];exact start
  exact hy (hit ▸ stays v x hx)

theorem layer (B h j : ℕ) (coh : coherent M e c E B h)
    (conn : ∀x y,∃ v : List (Letter E A B),(table M e c E B).evalFrom x v=y)
    (perms : ∀v : Window A B,Function.Injective (ret M e c v.val))
    (many : 1<count M e c E (j+1)) :
    h*count M e c E (j+1)≤(shell M e j).card := by
  classical
  let O:=Class M e c E (j+1)
  let _ : Fintype O:=Fintype.ofFinite O
  let f:=name M e c E (j+1)
  have eq : count M e c E (j+1)=Fintype.card O:=Nat.card_eq_fintype_card
  have two : Nontrivial O:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have all : Function.Surjective f:=Quotient.mk_surjective
  rw [eq]
  apply ThickOrbitLayers.layer M e c (f ∘ E) j B h
  · intro w len i;exact stable M e c E _ ⟨w,len⟩ i
  · intro w len;exact perms ⟨w,len⟩
  · intro i
    obtain ⟨D,sz,same⟩:=coh i
    refine ⟨D,sz,fun k hk => ⟨congrArg f (same k hk).1,fun w wl => congrArg f ((same k hk).2 ⟨w,wl⟩)⟩⟩
  · intro o
    obtain ⟨p,other⟩:=exists_ne o
    obtain ⟨b,hb⟩:=all p
    exact exit M e c E f B o (all o) ⟨b,hb ▸ other⟩ conn

theorem budget (inj : Function.Injective e) (B h : ℕ) (pos : 0<h)
    (coh : coherent M e c E B h)
    (conn : ∀x y,∃v : List (Letter E A B),(table M e c E B).evalFrom x v=y)
    (perms : ∀v : Window A B,Function.Injective (ret M e c v.val)) (J : ℕ) :
    (∑ j ∈ range J,(count M e c E (j+1)-1)) ≤ (Fintype.card Q-Fintype.card I)/h := by
  have bnd:=ThickOrbitLayers.sumBudget M e (fun j => count M e c E (j+1)) h
    (fun j m => layer M e c E B h j coh conn perms m) inj J
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm]
  omega

theorem price (onto : Function.Surjective E) (inj : Function.Injective e) (J h t : ℕ)
    (pos : 0<h) (coh : coherent M e c E (J+1) h)
    (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀v : Window A (J+1),Function.Injective (ret M e c v.val)) (x y : C) :
    ∃ w : List (Letter E A (J+1)),(table M e c E (J+1)).evalFrom x w=y ∧
      cost (fun u : Letter E A (J+1) => t+u.1.val.length) w ≤
      (Fintype.card C-1)*(t+1)+(Fintype.card Q-Fintype.card I)/h := by
  have paths (a b : C) : ∃v : List (Letter E A (J+1)),(table M e c E (J+1)).evalFrom a v=b := by
    obtain ⟨w,_,hit⟩:=BlockOrbitGraph.fromOrbit M e c E onto (J+1) perms a b (conn a b)
    exact ⟨w,hit⟩
  exact BlockOrbitPrice.fromBudget M e c E onto J t _ (budget M e c E inj _ h pos coh paths perms J)
    perms x y (conn x y)

#print axioms layer
#print axioms budget
#print axioms price
end BlockShellBudget
