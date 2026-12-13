import StrictHall
import BadSeven
import MajorityThree

/-! Strict Hall excludes two vertices with equal neighbours off that pair.
The adjacent case splits off a saturated triangle, and the nonadjacent
case contradicts strictness on the pair itself. -/
namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1800000 in
theorem noTwins {I : Type} [DecidableEq I] [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (refl : ∀ i,R i i) (k : ℕ) (lo : 2≤k) (U : Finset I) (uc : U.card=2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) (deg : ∀ x∈U,(nbr R U x).card=3) :
    ∀ i∈U,∀ j∈U,i≠j → ∃ t∈U,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t) := by
  classical
  intro i hi j hj ne
  by_contra! twins
  have eq (t : I) (ht : t∈U) (ti : t≠i) (tj : t≠j) : R i t ↔ R j t := twins t ht ti tj
  have nn (a b : I) : b∈nbr R U a ↔ b∈U ∧ R a b:=by simp [nbr]
  have dc:=deg i hi
  have ec : ({i,j} : Finset I).card=2:=card_pair ne
  by_cases link : R i j
  swap
  · have ind : Independent R {i,j}:=by
      intro a ha b hb d h
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact d rfl
      · exact link h
      · exact link (sym _ _ h)
      · exact d rfl
    have lt:=strictHall R sym refl k U cap avoid {i,j} (by simp [insert_subset_iff,hi,hj]) ind (by simp)
    have sub : extN R U {i,j} ⊆ (nbr R U i).erase i := by
      intro t ht
      obtain ⟨tu,y,hy,d,h⟩:=(edges _ _ _ _).mp ht
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_erase.mpr ⟨d.symm,(nn _ _).mpr ⟨tu,h⟩⟩
      have ti : t≠i:=by
        intro same
        subst t
        exact link (sym _ _ h)
      exact mem_erase.mpr ⟨ti,(nn _ _).mpr ⟨tu,(eq _ tu ti d.symm).mpr h⟩⟩
    have bound:=card_le_card sub
    rw [card_erase_of_mem ((nn i i).mpr ⟨hi,refl i⟩),dc] at bound
    omega
  obtain ⟨z,hz,out⟩:=not_subset.mp (show ¬nbr R U i⊆{i,j} from fun h => by
    have c:=card_le_card h
    omega)
  obtain ⟨zu,iz⟩:=(nn _ _).mp hz
  simp only [mem_insert,mem_singleton,not_or] at out
  have jz:=(eq _ zu out.1 out.2).mp iz
  let T : Finset I:={z,i,j}
  have ts : T⊆U:=by simp [T,insert_subset_iff,zu,hi,hj]
  have tc : T.card=3:=by
    rw [show T=insert z {i,j} from rfl,card_insert_of_notMem (by simpa using out),ec]
  have full (a : I) (ha : a∈T) : nbr R U a=T := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [tc,deg a (ts ha)])
    intro b hb
    refine (nn _ _).mpr ⟨ts hb,?_⟩
    simp only [T,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact refl _
    · exact sym _ _ iz
    · exact sym _ _ jz
    · exact iz
    · exact refl _
    · exact link
    · exact jz
    · exact sym _ _ link
    · exact refl _
  obtain ⟨Y,ys,yc,yi,mi,mj⟩:=avoid i hi j hj link
  let Z:=Y\T
  have ze : k≤Z.card+1:=by
    have sub : Y∩T⊆{z}:=by
      intro b hb
      obtain ⟨hy,ht⟩:=mem_inter.mp hb
      simp only [T,mem_insert,mem_singleton] at ht
      rcases ht with h|rfl|rfl
      · exact mem_singleton.mpr h
      · exact (mi hy).elim
      · exact (mj hy).elim
    have bound:=card_le_card sub
    rw [card_singleton] at bound
    have size:=card_sdiff_add_card_inter Y T
    change k≤(Y\T).card+1
    omega
  have zz : Z⊆Y:=sdiff_subset
  have zs:=zz.trans ys
  have zi : Independent R Z:=fun a ha b hb d => yi _ (zz ha) _ (zz hb) d
  have lt:=strictHall R sym refl k U cap avoid Z zs zi (card_pos.mp (by omega))
  have outside : extN R U Z ⊆ U\(T∪Z):=by
    intro b hb
    obtain ⟨bu,a,ha,d,ab⟩:=(edges _ _ _ _).mp hb
    refine mem_sdiff.mpr ⟨bu,?_⟩
    intro inside
    rcases mem_union.mp inside with bt|bz
    · have h : a∈nbr R U b := (nn _ _).mpr ⟨zs ha,sym _ _ ab⟩
      rw [full b bt] at h
      exact (mem_sdiff.mp ha).2 h
    exact zi a ha b bz d ab
  have bound:=card_le_card outside
  have sep : Disjoint T Z:=disjoint_left.mpr (fun _ t z => (mem_sdiff.mp z).2 t)
  rw [card_sdiff_of_subset (union_subset ts zs),card_union_of_disjoint sep,tc,uc] at bound
  omega

#print axioms noTwins
end LongReturns.Seven56
