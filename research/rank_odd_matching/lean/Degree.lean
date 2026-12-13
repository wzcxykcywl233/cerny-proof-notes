import StrictHall
import MajorityThree
import BadSeven

/-! The only graphs on at most 2k+1 labels without a point or edge
meeting all maximum k-sets have exactly 2k+1 vertices and degree two. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I] [Fintype I]

theorem regular (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset I) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    U.card=2*k+1 ∧ ∀ x∈U,(nbr R U x).card=3 := by
  classical
  obtain ⟨i,iu⟩:=pos
  obtain ⟨D,du,dc,di,_,_⟩:=avoid i iu i iu (refl i)
  have large:=strictHall R sym refl k U cap avoid D du di (card_pos.mp (by omega))
  have upper : extN R U D⊆U\D := by
    intro j hj
    obtain ⟨ju,t,td,ne,ed⟩:=(edges _ _ _ _).mp hj
    exact mem_sdiff.mpr ⟨ju,fun jd => di t td j jd ne ed⟩
  have up:=card_le_card upper
  rw [card_sdiff_of_subset du] at up
  have uc : U.card=2*k+1:=by omega
  refine ⟨uc,?_⟩
  intro x hx
  obtain ⟨A,sub,ac,_,f,fi,mate⟩:=matchAway R sym refl k U x hx cap avoid
  have outside : (nbr R U x).erase x=extN R U {x} := by
    ext j
    simp only [nbr,mem_erase,mem_filter,edges,mem_singleton,exists_eq_left]
    rw [ne_comm (a:=x) (b:=j)]
    tauto
  have h:=strictHall R sym refl k U cap avoid {x} (singleton_subset_iff.mpr hx)
    (by simp [Independent]) (singleton_nonempty _)
  have b:=atMostTwo R sym k U x hx uc cap (fun y hy z hz _ => avoid y hy z hz)
    A sub ac f fi mate ((nbr R U x).erase x) (by
      intro y hy
      obtain ⟨ne,m⟩:=mem_erase.mp hy
      obtain ⟨yu,ed⟩:=mem_filter.mp m
      exact ⟨mem_erase.mpr ⟨ne,yu⟩,ed⟩)
  have n : x∈nbr R U x:=by simp [nbr,hx,refl]
  rw [card_singleton,← outside,card_erase_of_mem n] at h
  rw [card_erase_of_mem n] at b
  omega
#print axioms regular
end LongReturns.Seven56
