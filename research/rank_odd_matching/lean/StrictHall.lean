import MatchCore

/-! If every singleton and edge is missed by a maximum independent set,
Hall's inequality on any nonempty independent set has a spare vertex. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

def Miss (R : I→I→Prop) (k : ℕ) (U : Finset I) :=
  ∀ i∈U,∀ j∈U,R i j → ∃ Y : Finset I,Y⊆U ∧ Y.card=k ∧ Independent R Y ∧ i∉Y ∧ j∉Y

open scoped Classical in
noncomputable def extN (R : I→I→Prop) (U A : Finset I) :=
  U.filter (fun j => ∃ i∈A,i≠j ∧ R i j)

theorem edges (R : I→I→Prop) (U A : Finset I) (j : I) :
    j∈extN R U A ↔ j∈U ∧ ∃ i∈A,i≠j ∧ R i j := by
  classical
  simp [extN]

set_option maxHeartbeats 1000000 in
theorem strictHall (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U)
    (A : Finset I) (sub : A⊆U) (ind : Independent R A) (pos : A.Nonempty) :
    A.card < (extN R U A).card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨i,hi⟩:=pos
    have iu:=sub hi
    obtain ⟨j,ju,ne,adj⟩ : ∃ j∈U,i≠j ∧ R i j := by
      by_contra! no
      obtain ⟨Z,zu,zc,zi,out,_⟩:=avoid i iu i iu (refl i)
      have mix : Independent R (insert i Z) := by
        intro a ha b hb h
        rcases mem_insert.mp ha with rfl|aZ <;> rcases mem_insert.mp hb with rfl|bZ
        · exact (h rfl).elim
        · exact no b (zu bZ) h
        · exact fun e => no a (zu aZ) h.symm (sym _ _ e)
        · exact zi a aZ b bZ h
      have big:=cap _ (insert_subset iu zu) mix
      rw [card_insert_of_notMem out,zc] at big
      omega
    obtain ⟨Y,yu,yc,yi,out,miss⟩:=avoid i iu j ju adj
    let N := extN R U
    have le : A∩Y⊂A := ssubset_of_subset_of_ne inter_subset_left (by
      intro eq; exact out (mem_inter.mp (show i∈A∩Y from by rw [eq];exact hi)).2)
    have mixed : Independent R (A∪(Y\N A)) := by
      intro x hx y hy h
      rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
      · exact ind x ax y ay h
      · obtain ⟨t,m⟩:=mem_sdiff.mp by'
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,x,ax,h,xy⟩)
      · obtain ⟨t,m⟩:=mem_sdiff.mp bx
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,y,ay,h.symm,sym _ _ xy⟩)
      · exact yi x (mem_sdiff.mp bx).1 y (mem_sdiff.mp by').1 h
    have room:=cap _ (union_subset sub (sdiff_subset.trans yu)) mixed
    have inside : N (A∩Y)⊆N A\Y := by
      intro t ht
      obtain ⟨tu,x,hx,ne',ed⟩:=(edges _ _ _ _).mp ht
      obtain ⟨ax,yx⟩:=mem_inter.mp hx
      exact mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨tu,x,ax,ne',ed⟩,fun h => yi _ yx _ h ne' ed⟩
    have low : (A∩Y).card < (N A\Y).card := by
      by_cases e : (A∩Y).Nonempty
      · exact lt_of_lt_of_le (ih _ le (le.le.trans sub)
          (fun x hx y hy => ind x (le.le hx) y (le.le hy)) e) (card_le_card inside)
      rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      exact card_pos.mpr ⟨j,mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨ju,i,hi,ne,adj⟩,miss⟩⟩
    have left:=card_union_add_card_inter A (Y\N A)
    have right:=card_le_card (show A∩(Y\N A) ⊆ A∩Y from
      fun t h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
    have b1:=card_sdiff_add_card_inter Y (N A)
    have b2:=card_sdiff_add_card_inter (N A) Y
    rw [inter_comm Y] at b1
    change A.card < (N A).card
    omega

theorem matchAway [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I) (x : I) (hx : x∈U)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    ∃ A : Finset I,A⊆U.erase x ∧ A.card=k ∧ Independent R A ∧
      ∃ f : A→I,Function.Injective f ∧ ∀ i,f i∈U.erase x ∧ f i∉A ∧ R i.val (f i) := by
  classical
  obtain ⟨A,sub,ac,ai,miss,_⟩:=avoid x hx x hx (refl x)
  refine ⟨A,fun j hj => mem_erase.mpr ⟨fun e => miss (e ▸ hj),sub hj⟩,ac,ai,?_⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i : A => fun j : I => j∈U.erase x ∧ j∉A ∧ R i.val j)).mp
  intro D
  by_cases small : D=∅
  · simp [small]
  let S:=D.image (fun i : A => i.val)
  have sa : S⊆A := by intro i hi;obtain ⟨j,_,rfl⟩:=mem_image.mp hi;exact j.property
  have eq : S.card=D.card:=card_image_of_injective _ Subtype.val_injective
  have lt:=strictHall R sym refl k U cap avoid S (sa.trans sub)
    (fun i hi j hj => ai i (sa hi) j (sa hj)) ((nonempty_iff_ne_empty.mpr small).image _)
  apply le_trans (b:=(extN R U S |>.erase x).card)
  · by_cases e : x∈extN R U S
    · rw [card_erase_of_mem e];omega
    · rw [erase_eq_of_notMem e];omega
  apply card_le_card
  intro j hj
  obtain ⟨ne,inN⟩:=mem_erase.mp hj
  obtain ⟨ju,i,hi,diff,rel⟩:=(edges _ _ _ _).mp inN
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,z,hz,mem_erase.mpr ⟨ne,ju⟩,fun h => ai _ z.property _ h diff rel,rel⟩

#print axioms strictHall
#print axioms matchAway
end LongReturns.Seven56
