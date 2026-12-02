import ParamEdgeRoute
import RegularSixEdges

/-! Partition the fifteen physical-label pairs by their positive permutation
orbits; moving inside one class pays for its own distinct edges. -/
namespace OrbitPairClasses
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth RegularSixEdges

theorem contained (A : Set Perm) (K U : Edge) (hit : U∈orbitEdges A K) :
    orbitEdges A U⊆orbitEdges A K := by
  intro V hv
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hv
  clear hv
  induction w with
  | nil => simpa using hit
  | cons a w ih => rw [pre_cons];exact back_mem _ _ _ _ ih

theorem same (A : Set Perm) (K U : Edge) (hit : U∈orbitEdges A K) :
    orbitEdges A U=orbitEdges A K := by
  apply le_antisymm (contained A K U hit)
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hit
  clear hit
  apply contained
  induction w with
  | nil => simp [seed]
  | cons a w ih =>
    rw [pre_cons]
    have member := (back_iff (back a (pre A K w)) a (pre A K w)).mp (seed A _)
    exact contained _ _ _ member ih

noncomputable def classes (A : Set Perm) : Finset Family :=
  (univ.powersetCard 2 : Family).image (orbitEdges A)

theorem of_pair (A : Set Perm) (U : Edge) (sz : U.card=2) :
    orbitEdges A U∈classes A := mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)

theorem member (A : Set Perm) (E : Family) (h : E∈classes A) :
    ∀ U∈E,U.card=2 ∧ orbitEdges A U=E := by
  obtain ⟨K,hk,rfl⟩ := mem_image.mp h
  have k := (mem_powersetCard.mp hk).2
  exact fun U hu => ⟨(EdgeOrbitSix.size _ _ _ hu).trans k,same _ _ _ hu⟩

theorem nonempty (A : Set Perm) (E : Family) (h : E∈classes A) : E.Nonempty := by
  obtain ⟨K,_,rfl⟩ := mem_image.mp h
  exact ⟨K,seed _ _⟩

theorem disjoint (A : Set Perm) :
    ((classes A : Finset Family) : Set Family).PairwiseDisjoint id := by
  intro E he F hf ne
  apply disjoint_left.mpr
  intro U hu hv
  exact ne ((member A E he U hu).2.symm.trans (member A F hf U hv).2)

theorem total (A : Set Perm) : (∑ E∈classes A,E.card)=15 := by
  have all : (classes A).biUnion id=(univ.powersetCard 2 : Family) := by
    apply Finset.ext
    intro U
    rw [Finset.mem_biUnion,Finset.mem_powersetCard]
    constructor
    · rintro ⟨E,he,hu⟩
      exact ⟨subset_univ U,(member A E he U hu).1⟩
    · rintro ⟨_,sz⟩
      exact ⟨orbitEdges A U,of_pair A U sz,seed A U⟩
  calc
    _=((classes A).biUnion id).card := (card_biUnion (disjoint A)).symm
    _=_ := by rw [all,card_powersetCard,card_univ,Fintype.card_fin];decide

theorem act (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (E : Family) (he : E∈classes A) (U V : Edge) (u : U∈E) (v : V∈E) :
    ∃ w : List A,cost p w≤(E.card-1)*C+(E.card/2)*D ∧
      ∀ i∈U,(action A).evalFrom i w∈V := by
  classical
  have ov := (member A E he V v).2
  have cl (W : Edge) (hw : W∈E.erase U) : W.card=2 := (member A E he W (mem_erase.mp hw).2).1
  have cap : (E.erase U).card≤E.card-1 := (card_erase_of_mem u).le
  have room : 0<E.card := card_pos.mpr ⟨U,u⟩
  obtain ⟨w,wl,eq⟩ := ParamEdgeRoute.to_predicate A p cheap C D (E.card-1) cp fp chain V (·=U)
    (E.erase U) cl cap (fun W hw ne => mem_erase.mpr ⟨ne,ov ▸ hw⟩) ⟨U,ov ▸ u,rfl⟩
  refine ⟨w,by simpa [show E.card-1+1=E.card by omega] using wl,?_⟩
  exact fun i hi => (mem_pre _ _ _ _).mp (eq ▸ hi)

#print axioms act
#print axioms total
end OrbitPairClasses
