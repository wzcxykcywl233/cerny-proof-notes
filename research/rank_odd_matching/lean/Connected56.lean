import StrictHall

/-! The strict Hall bound also forces connectivity at odd order. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

theorem cutEdge (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (refl : ∀ i,R i i) (k : ℕ) (U : Finset I) (uc : U.card≤2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) (A : Finset I) (sub : A⊆U) (pos : A.Nonempty)
    (other : (U\A).Nonempty) :
    ∃ i∈A,∃ j∈U\A,R i j := by
  classical
  by_contra! no
  obtain ⟨a,ha⟩:=pos
  obtain ⟨X,xs,xc,xi,_,_⟩:=avoid a (sub ha) a (sub ha) (refl a)
  have bound (S : Finset I) (ss : S⊆U) (sp : S.Nonempty)
      (stay : ∀ i∈S,∀ j∈U,R i j → j∈S) : 2*(X∩S).card < S.card := by
    by_cases empty : X∩S=∅
    · rw [empty,card_empty]
      exact card_pos.mpr sp
    have h:=strictHall R sym refl k U cap avoid (X∩S) (inter_subset_right.trans ss)
      (fun i hi j hj => xi i (mem_inter.mp hi).1 j (mem_inter.mp hj).1) (nonempty_iff_ne_empty.mpr empty)
    have t : extN R U (X∩S) ⊆ S\(X∩S) := by
      intro j hj
      obtain ⟨ju,i,hx,diff,ed⟩:=(edges _ _ _ _).mp hj
      exact mem_sdiff.mpr ⟨stay i (mem_inter.mp hx).2 j ju ed,
        fun hs => xi i (mem_inter.mp hx).1 j (mem_inter.mp hs).1 diff ed⟩
    have upper:=card_le_card t
    rw [card_sdiff_of_subset inter_subset_right] at upper
    omega
  have left:=bound A sub ⟨a,ha⟩ (by
    intro i hi j hj ed
    by_contra outside
    exact no i hi j (mem_sdiff.mpr ⟨hj,outside⟩) ed)
  have right:=bound (U\A) sdiff_subset other (by
    intro i hi j hj ed
    exact mem_sdiff.mpr ⟨hj,fun inside => no j inside i hi (sym _ _ ed)⟩)
  have split : X∩(U\A)=X\A:=by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,xs h.1,h.2⟩⟩
  rw [card_sdiff_of_subset sub,split] at right
  have eq:=card_sdiff_add_card_inter X A
  omega

#print axioms cutEdge
end LongReturns.Seven56
