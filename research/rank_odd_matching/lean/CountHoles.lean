import TwoWords

/-! The three omitted vertices must be independent. Every inner vertex
uses at least two crossing edges, leaving at most one unused incidence
among the three outer vertices. -/
namespace LongReturns.Seven56
open Finset

set_option maxHeartbeats 700000 in
theorem holes {I : Type} [DecidableEq I] (R : I→I→Prop)
    (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) (U X : Finset I)
    (sub : X⊆U) (lo : 7≤X.card) (diff : U.card=X.card+3)
    (deg : ∀ i∈X,(nbr R X i).card=3)
    (small : ∀ i∈U,5≤(nbr R U i).card ∧ (nbr R U i).card≤6) :
    ∀ i∈U\X,(nbr R X i).card+1=(nbr R U i).card := by
  classical
  let Y:=U\X
  have yc : Y.card=3 := by unfold Y;rw [card_sdiff_of_subset sub];omega
  have yu : Y⊆U:=sdiff_subset
  have split (i : I) : (nbr R X i).card+(nbr R Y i).card=(nbr R U i).card := by
    have sep : Disjoint (nbr R X i) (nbr R Y i) := by
      apply disjoint_left.mpr
      intro j jx jy
      exact (mem_sdiff.mp (mem_filter.mp jy).1).2 (mem_filter.mp jx).1
    rw [←card_union_of_disjoint sep]
    apply congrArg Finset.card
    ext j
    simp only [nbr,Y,mem_filter,mem_union,mem_sdiff]
    have : j∈X → j∈U := fun h => sub h
    tauto
  have flip : (∑ i∈X,(nbr R Y i).card)=(∑ j∈Y,(nbr R X j).card) := by
    have count (i : I) (S : Finset I) :
        (nbr R S i).card=∑ j∈S,if R i j then 1 else 0 := by
      unfold nbr
      rw [card_eq_sum_ones,sum_filter]
    simp_rw [count]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [show R i j ↔ R j i from ⟨sym i j,sym j i⟩]
  have low : (∑ _i∈X,(2:ℕ))≤∑ i∈X,(nbr R Y i).card := by
    apply sum_le_sum
    intro i hi
    have := (small i (sub hi)).1
    have := split i
    have := deg i hi
    omega
  rw [sum_const,smul_eq_mul,flip] at low
  have self (i : I) (hi : i∈Y) : i∈nbr R Y i := mem_filter.mpr ⟨hi,refl i⟩
  have two (i j : I) (hi : i∈Y) (hj : j∈Y) (ne : i≠j) (edge : R i j) :
      (nbr R X i).card≤4 := by
    have js : j∈nbr R Y i := mem_filter.mpr ⟨hj,edge⟩
    have b:=card_le_card (show ({i,j}:Finset I)⊆nbr R Y i from
      insert_subset_iff.mpr ⟨self i hi,singleton_subset_iff.mpr js⟩)
    rw [card_pair ne] at b
    have := split i
    have := (small i (yu hi)).2
    omega
  intro i hi
  have one : nbr R Y i = {i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (self i hi))
    intro j hj
    obtain ⟨jy,edge⟩:=mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra neq
    have ne : j≠i := neq
    have ci:=two i j hi jy ne.symm edge
    have cj:=two j i jy hi ne (sym i j edge)
    have upper : (∑ t∈Y,((nbr R X t).card+(if t=i then 1 else 0)+(if t=j then 1 else 0)))
        ≤ ∑ _t∈Y,(5:ℕ) := by
      apply sum_le_sum
      intro t ht
      by_cases ti : t=i
      · subst t
        simp [ne.symm,show (nbr R X i).card+1≤5 by omega]
      by_cases tj : t=j
      · subst t
        simp [ne,show (nbr R X j).card+1≤5 by omega]
      simp only [if_neg ti,if_neg tj,add_zero]
      have := card_pos.mpr ⟨t,self t ht⟩
      have := split t
      have := (small t (yu ht)).2
      omega
    have iy : i∈Y:=hi
    simp only [sum_add_distrib,sum_ite_eq',if_pos iy,if_pos jy,sum_const,smul_eq_mul,yc] at upper
    omega
  have b:=split i
  rwa [one,card_singleton] at b

#print axioms holes
end LongReturns.Seven56
