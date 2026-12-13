import SwapNine

/-! Inside an odd-sized ambient set a family of twin-free regular
copies obtained by deleting two points has a transversal of size at most
three, intersecting each copy exactly once. -/
namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

theorem eraseTwo (U X : Finset I) (a x : I)
    (sub : X⊆U) (size : U.card=X.card+2) (aU : a∈U) (xU : x∈U)
    (na : a∉X) (nx : x∉X) (ne : a≠x) : (U.erase a).erase x=X := by
  symm
  apply eq_of_subset_of_card_le
  · intro t h
    exact mem_erase.mpr ⟨fun e => nx (e ▸ h),mem_erase.mpr ⟨fun e => na (e ▸ h),sub h⟩⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,xU⟩),card_erase_of_mem aU]
    omega

theorem missingSwap (U : Finset I) (P : Finset I→Prop) (k : ℕ)
    (odd : k%2=1) (uc : U.card=k+2)
    (sz : ∀ X,P X → X.card=k)
    (missing : ∀ a∈U,∃ X : Finset I,X⊆U ∧ P X ∧ a∉X) :
    ∃ a∈U,∃ x∈U.erase a,∃ y∈U.erase a,
      x≠y ∧ P ((U.erase a).erase x) ∧ P ((U.erase a).erase y) := by
  classical
  let F := (U.powersetCard 2).filter (fun E => P (U\E))
  have good (E : Finset I) (h : E∈F) : E⊆U ∧ E.card=2 ∧ P (U\E) := by
    simpa only [F,mem_filter,mem_powersetCard,and_assoc] using h
  have cover : F.biUnion id=U := by
    ext a
    constructor
    · intro h
      obtain ⟨E,hE,ha⟩:=mem_biUnion.mp h
      exact (good E hE).1 ha
    · intro ha
      obtain ⟨X,s,p,out⟩:=missing a ha
      have eq : U\(U\X)=X:=by
        ext i
        simp only [mem_sdiff]
        exact ⟨fun ⟨h,t⟩ => by by_contra n;exact t ⟨h,n⟩,fun h => ⟨s h,fun t => t.2 h⟩⟩
      apply mem_biUnion.mpr
      exact ⟨U\X,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨sdiff_subset,by rw [card_sdiff_of_subset s,uc,sz X p];omega⟩,by rwa [eq]⟩,
        mem_sdiff.mpr ⟨ha,out⟩⟩
  have other (a : I) (E : Finset I) (e : E∈F) (ha : a∈E) :
      ∃ x∈U.erase a,E={a,x} ∧ P ((U.erase a).erase x) := by
    obtain ⟨s,count,prop⟩:=good E e
    have pos : (E.erase a).Nonempty:=card_pos.mp (by rw [card_erase_of_mem ha,count];decide)
    obtain ⟨x,hx⟩:=pos
    obtain ⟨ne,xe⟩:=mem_erase.mp hx
    have eq : E={a,x} := (eq_of_subset_of_card_le
      (show ({a,x}:Finset I)⊆E from insert_subset ha (singleton_subset_iff.mpr xe)) (by rw [count,card_pair ne.symm])).symm
    refine ⟨x,mem_erase.mpr ⟨ne,s xe⟩,eq,?_⟩
    have er : (U.erase a).erase x=U\E := by
      ext i
      simp only [eq,mem_sdiff,mem_insert,mem_singleton,mem_erase]
      tauto
    rwa [er]
  by_contra fail
  have dis : (F : Set (Finset I)).PairwiseDisjoint id := by
    intro E e D h ne
    apply disjoint_left.mpr
    intro a ha da
    obtain ⟨x,hx,xe,px⟩:=other a E e ha
    obtain ⟨y,hy,yd,py⟩:=other a D h da
    exact fail ⟨a,(good _ e).1 ha,x,hx,y,hy,fun eq => ne (by rw [xe,yd,eq]),px,py⟩
  have eq : U.card=F.card*2 := by
    rw [←cover,card_biUnion dis]
    calc
      _ = ∑ _∈F, (2:ℕ) := sum_congr rfl (fun E h => (good E h).2.1)
      _ = _ := by simp
  omega

theorem transversal (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (odd : k%2=1) (U : Finset I) (size : U.card=k+2) :
    ∃ V : Finset I, ∀ X : Finset I,X⊆U → Shape R k d X → (X∩V).card=1 := by
  by_cases miss : ∀ a∈U,∃ X : Finset I,X⊆U ∧ Shape R k d X ∧ a∉X
  swap
  · push Not at miss
    obtain ⟨a,_,yes⟩:=miss
    exact ⟨{a},fun X s h => by rw [inter_singleton_of_mem (yes _ s h),card_singleton]⟩
  obtain ⟨a,au,x,xh,y,yh,ne,left,right⟩:=
    missingSwap U (Shape R k d) k odd size (fun X h => h.1) miss
  have first:=incompatible R sym refl k d U a x y xh yh ne left right
  by_cases closed : Shape R k d ((U.erase x).erase y)
  swap
  · refine ⟨{x,y},?_⟩
    intro X s h
    by_cases hx : x∈X
    · have out:=first X s h hx
      have eq : X∩{x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
    · have present : y∈X := by
        by_contra out
        apply closed
        rw [eraseTwo U X x y s (by rw [h.1,size]) (mem_erase.mp xh).2 (mem_erase.mp yh).2 hx out ne]
        exact h
      have eq : X∩{x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
  obtain ⟨xa,xu⟩:=mem_erase.mp xh
  obtain ⟨ya,yu⟩:=mem_erase.mp yh
  have second:=incompatible R sym refl k d U x a y (mem_erase.mpr ⟨xa.symm,au⟩)
    (mem_erase.mpr ⟨ne.symm,yu⟩) ya.symm (by rwa [erase_right_comm]) closed
  have third:=incompatible R sym refl k d U y a x (mem_erase.mpr ⟨ya.symm,au⟩)
    (mem_erase.mpr ⟨ne,xu⟩) xa.symm (by rwa [erase_right_comm]) (by rwa [erase_right_comm])
  refine ⟨{a,x,y},?_⟩
  intro X s h
  have one:=first X s h
  have two:=second X s h
  have three:=third X s h
  have any : a∈X ∨ x∈X ∨ y∈X := by
    by_contra! out
    have eq:=eraseTwo U X a x s (by rw [h.1,size]) au xu out.1 out.2.1 xa.symm
    exact out.2.2 (eq ▸ mem_erase.mpr ⟨ne.symm,yh⟩)
  rcases any with ha|hx|hy
  · have eq : X∩{a,x,y}={a} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]

#print axioms missingSwap
#print axioms transversal
end LongReturns.Seven56
