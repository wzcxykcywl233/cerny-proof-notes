import PrimeOrder

/-! Adjacent vertices of degree two on a shortest odd cycle. A vertex
can see at most two cycle positions. The conclusion holds whenever the
vertices outside the cycle are fewer than a quarter of its length. -/
namespace LongReturns.Window55
open Finset OddCycle TightOdd
open Fin.CommRing

set_option maxHeartbeats 1200000 in
theorem bareGeneral {I : Type} [Fintype I] (g : ℕ) (large : 7≤g)
    (bound : 4*(Fintype.card I-g)<g)
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (short : ∀ m,m<g → ¬ClosedOdd R m) (cycle : ClosedOdd R g) :
    ∃ x y : I,x≠y ∧ R x y ∧ (∃ z,∀ t,R x t → t=y ∨ t=z) ∧
      (∃ z,∀ t,R y t → t=x ∨ t=z) := by
  classical
  let _ : NeZero g:=⟨by omega⟩
  obtain ⟨v,close,edge,inj⟩:=simple R g cycle short
  let f : Fin g→I := fun i => v i.val
  have fi : Function.Injective f:=inj
  have odd:=cycle.1
  have adjacent (i : Fin g) : R (f i) (f (i+1)) := by
    have h:=edge _ i.isLt
    unfold f
    rcases PrimeOrder.inc (by omega) i with a | ⟨a,b⟩
    · rw [a];exact h
    · rw [b,close] at h
      rw [a];exact h
  have walk (i j : ℕ) (ij : i≤j) (jr : j≤g) : Walk R (j-i) (v i) (v j) := by
    refine ⟨fun x => v (i+x),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro x hx
    exact edge _ (by omega)
  have ordered (i j : Fin g) (ij : i.val≤j.val) (h : R (f i) (f j)) : Adj i j := by
    change R (v i.val) (v j.val) at h
    by_contra contra
    unfold Adj at contra
    by_cases even : (j.val-i.val)%2=0
    · exact short (j.val-i.val+1) (by omega)
        ⟨by omega,_,(walk _ _ ij j.isLt.le).cat (.one (sym _ _ h))⟩
    have back:=walk j.val g j.isLt.le le_rfl
    rw [close] at back
    exact short (i.val-0+1+(g-j.val)) (by omega)
      ⟨by omega,_,((walk 0 _ (Nat.zero_le _) i.isLt.le).cat (.one h)).cat back⟩
  have chord (i j : Fin g) (h : R (f i) (f j)) : i+1=j ∨ j+1=i := by
    apply (PrimeOrder.form (by omega) i j).mp
    rcases le_total i.val j.val with a|a
    · exact ordered i j a h
    have p:=ordered j i a (sym _ _ h)
    unfold Adj at *
    omega
  have gap (x : I) (i j : Fin g) (ij : i.val<j.val) (h : R x (f i)) (t : R x (f j)) :
      i.val+2=j.val ∨ j.val+2=i.val+g := by
    change R x (v i.val) at h
    change R x (v j.val) at t
    by_contra no
    by_cases even : (j.val-i.val)%2=0
    · have back:=walk j.val g j.isLt.le le_rfl
      rw [close] at back
      exact short (i.val-0+1+1+(g-j.val)) (by omega)
        ⟨by omega,_,(((walk 0 _ (Nat.zero_le _) i.isLt.le).cat
          (.one (sym _ _ h))).cat (.one t)).cat back⟩
    exact short (j.val-i.val+1+1) (by omega)
      ⟨by omega,_,((walk _ _ ij.le j.isLt.le).cat (.one (sym _ _ t))).cat (.one h)⟩
  let N (x : I):=univ.filter fun i => R x (f i)
  have shape (x : I) (i j : Fin g) (hi : i∈N x) (hj : j∈N x) (ne : i≠j) :
      i.val+2=j.val ∨ j.val+2=i.val+g ∨ j.val+2=i.val ∨ i.val+2=j.val+g := by
    rcases lt_or_gt_of_ne (show i.val≠j.val from fun h => ne (Fin.ext h)) with a|a
    · have t:=gap x i j a (mem_filter.mp hi).2 (mem_filter.mp hj).2
      tauto
    have t:=gap x j i a (mem_filter.mp hj).2 (mem_filter.mp hi).2
    tauto
  have few (x : I) : (N x).card≤2 := by
    by_cases h : 1<(N x).card
    · obtain ⟨i,hi,j,hj,ij⟩:=one_lt_card.mp h
      have sub : N x ⊆ {i,j} := by
        intro t ht
        simp only [mem_insert,mem_singleton]
        by_contra! no
        have u:=shape x i j hi hj ij
        have p:=shape x t i ht hi no.1
        have q:=shape x t j ht hj no.2
        omega
      exact (card_le_card sub).trans card_le_two
    omega
  let outsiders := (univ.image f)ᶜ
  let seen:=outsiders.biUnion N
  have seenBound : seen.card≤(Fintype.card I-g)*2 := by
    have h:=(card_biUnion_le (s:=outsiders) (t:=N)).trans
      (sum_le_sum (s:=outsiders) (fun x _ => few x))
    have s : outsiders.card=Fintype.card I-g := by
      rw [show outsiders = (univ.image f)ᶜ from rfl,card_compl,card_image_of_injective _ fi,
        card_univ,Fintype.card_fin]
    rw [sum_const,smul_eq_mul,s] at h
    exact h
  have twin : ∃ i : Fin g,i∉seen ∧ i+1∉seen := by
    by_contra! no
    have sub : seenᶜ.image (fun i => i+1)⊆seen := by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      exact no _ (mem_compl.mp hi)
    have h:=card_le_card sub
    rw [card_image_of_injective _ (fun _ _ w => add_right_cancel w),
      card_compl,Fintype.card_fin] at h
    omega
  have degree (i : Fin g) (bare : i∉seen) (t : I) (h : R (f i) t) :
      ∃ j, f j=t ∧ (i+1=j ∨ j+1=i) := by
    have inside : t∈univ.image f := by
      by_contra no
      exact bare (mem_biUnion.mpr ⟨t,mem_compl.mpr no,mem_filter.mpr ⟨mem_univ _,sym _ _ h⟩⟩)
    obtain ⟨j,_,rfl⟩:=mem_image.mp inside
    exact ⟨j,rfl,chord _ _ h⟩
  obtain ⟨i,hi,hj⟩:=twin
  refine ⟨f i,f (i+1),fun eq => ?_,adjacent i,⟨f (i-1),?_⟩,⟨f (i+1+1),?_⟩⟩
  · have eq':=fi eq
    have h:=PrimeOrder.inc (by omega) i
    rw [←eq'] at h
    omega
  · intro t h
    obtain ⟨j,rfl,eq|eq⟩:=degree i hi t h
    · exact Or.inl (congrArg f eq.symm)
    · exact Or.inr (congrArg f (eq_sub_of_add_eq eq))
  · intro t h
    obtain ⟨j,rfl,eq|eq⟩:=degree (i+1) hj t h
    · exact Or.inr (congrArg f eq.symm)
    · exact Or.inl (congrArg f (add_right_cancel eq))

theorem twoBare (R : Fin 11→Fin 11→Prop) (sym : ∀ i j,R i j → R j i)
    (short : ∀ m,m<9 → ¬ClosedOdd R m) (cycle : ClosedOdd R 9) :
    ∃ x y : Fin 11,x≠y ∧ R x y ∧ (∃ z,∀ t,R x t → t=y ∨ t=z) ∧
      (∃ z,∀ t,R y t → t=x ∨ t=z) :=
  bareGeneral 9 (by decide) (by rw [Fintype.card_fin];decide) R sym short cycle

#print axioms bareGeneral
#print axioms twoBare
end LongReturns.Window55
