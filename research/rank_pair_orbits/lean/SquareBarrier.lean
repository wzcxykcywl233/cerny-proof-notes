import StrictHall

/-! The square of the eleven-cycle obstructs an unrestricted
extension of the static scalar test to 2k+5 labels at k=3. -/
namespace LongReturns.SquareBarrier
open Finset Seven56 CommonCore

abbrev V := Fin 11

def block (i : V) : Finset V := {i,i+1,i+2}
def R (i j : V) : Prop := ¬Disjoint (block i) (block j)

theorem sym (i j : V) (h : R i j) : R j i := fun d => h d.symm

theorem refl (i : V) : R i i := by
  intro no
  have h : i∈block i := by simp [block]
  exact disjoint_left.mp no h h

theorem cap (Y : Finset V) (ind : Independent R Y) : Y.card≤3 := by
  have dis : (Y : Set V).PairwiseDisjoint block := by
    intro i hi j hj ne
    by_contra h
    exact ind i hi j hj ne h
  have size : ∀ i : V,(block i).card=3 := by decide
  have u := (Y.biUnion block).card_le_univ
  rw [card_biUnion dis] at u
  simp only [size,sum_const,smul_eq_mul,Fintype.card_fin,V] at u
  omega

def base : Finset V := {0,1,3,4,6,7,9}
def certs : Finset (Finset V) :=
  {{0,3,6},{0,3,7},{0,4,7},{1,4,7},{1,4,9},{1,6,9},{3,6,9}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseMiss : Miss R 3 base := by
  have ind : ∀ Y∈certs,Y⊆base ∧ Y.card=3 ∧ Independent R Y := by
    intro Y hy
    simp only [certs,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Independent R <;> decide
  have cert : ∀ i∈base,∀ j∈base,R i j → ∃ Y∈certs,i∉Y ∧ j∉Y := by
    unfold R
    decide
  intro i hi j hj e
  obtain ⟨Y,hY,l,r⟩:=cert i hi j hj e
  obtain ⟨sub,sz,good⟩:=ind Y hY
  exact ⟨Y,sub,sz,good,l,r⟩

def shift (a : V) (Y : Finset V) := Y.image (fun x => a+x)

private theorem shiftCard (a : V) (Y : Finset V) : (shift a Y).card=Y.card :=
  card_image_of_injective _ (add_right_injective a)

private theorem strip (a i j : V) (h : R (a+i) (a+j)) : R i j := by
  have eq (i : V) : block (a+i)=shift a (block i) := by simp [block,shift,add_assoc]
  intro d
  apply h
  rw [eq,eq]
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hi
  obtain ⟨c,hc,ne⟩:=mem_image.mp hj
  exact disjoint_left.mp d hb (add_left_cancel ne ▸ hc)

theorem shiftMiss (a : V) : Miss R 3 (shift a base) := by
  intro i hi j hj e
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hi
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hj
  obtain ⟨Y,sub,sz,ind,l,r⟩:=baseMiss b hb c hc (strip a b c e)
  refine ⟨shift a Y,image_mono _ sub,(shiftCard a Y).trans sz,?_,?_,?_⟩
  · intro s hs t ht ne h
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hs
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
    exact ind x hx y hy (fun eq => ne (congrArg (a+·) eq)) (strip a x y h)
  · intro h
    obtain ⟨x,hx,eq⟩:=mem_image.mp h
    exact l (add_left_cancel eq ▸ hx)
  intro h
  obtain ⟨y,hy,eq⟩:=mem_image.mp h
  exact r (add_left_cancel eq ▸ hy)

private theorem atZero (f : V→ℚ) (zero : ∀ a : V, ∑ z ∈ shift a base,f z=0) :
    f 0=2*∑ z : V,f z := by
  have identity : ∀ z : V, (if z∈shift 1 base then 1 else 0 : ℕ) +
      (if z∈shift 2 base then 1 else 0) + (if z∈shift 3 base then 1 else 0) +
      (if z=0 then 1 else 0)=2 := by decide
  have pt (z : V) : (if z∈shift 1 base then f z else 0) +
      (if z∈shift 2 base then f z else 0) + (if z∈shift 3 base then f z else 0) +
      (if z=0 then f z else 0)=2*f z := by
    have h:=congrArg (fun x : ℕ => (x:ℚ)*f z) (identity z)
    simpa only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
      add_mul,ite_mul,one_mul,zero_mul] using h
  have sum:=sum_congr (s₁:=univ) rfl (fun z _ => pt z)
  simpa only [sum_add_distrib,sum_ite_mem,univ_inter,sum_ite_eq',mem_univ,
    if_true,zero,zero_add,←mul_sum] using sum

theorem vanish (f : V→ℚ) (h : ∀ X : Finset V,X.card=7 → Miss R 3 X → ∑ z ∈ X,f z=0) :
    ∀ i,f i=0 := by
  have zero (a : V) := h _ (show (shift a base).card=7 by rw [shiftCard];decide) (shiftMiss a)
  have eq (i : V) : f i=2*∑ z : V,f z := by
    have step (a : V) : ∑ z ∈ shift a base,f (i+z)=0 := by
      have u := zero (i+a)
      unfold shift at u ⊢
      rw [sum_image (add_right_injective _).injOn] at u ⊢
      simpa only [add_assoc] using u
    have t:=atZero (fun z => f (i+z)) step
    rw [add_zero,show (∑ z : V,f (i+z))=∑ z : V,f z from Equiv.sum_comp (Equiv.addLeft i) f] at t
    exact t
  have u := zero 0
  rw [sum_congr rfl (fun z _ => eq z),sum_const,nsmul_eq_mul,shiftCard,
    show base.card=7 by decide] at u
  intro i
  rw [eq]
  norm_num at u
  linarith

theorem barrier :
    ¬∃ f : V→ℚ, (∀ z,f z≠0) ∧
       ∀ X : Finset V,X⊆univ → X.card=7 → Miss R 3 X → ∑ z ∈ X,f z=0 := by
  rintro ⟨f,nz,zero⟩
  exact nz 0 (vanish f (fun X => zero X (subset_univ _)) 0)

#print axioms sym
#print axioms refl
#print axioms cap
#print axioms shiftMiss
#print axioms vanish
#print axioms barrier
end LongReturns.SquareBarrier
