import OrbitDegrees
import TwoMatchCut
import IndependentTriple

/-! Three different invariant perfect matchings use all nine edges across the
two independent sides of the first two. Any fourth edge orbit is disconnected. -/
namespace ThreeMatchObstruction
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges OrbitPairClasses

theorem crossing (E : Family) (one : ∀ i,(nb E i).card=1) (T : Edge) (tr : T.card=3) :
    ∃ U∈E,U∈SmallEdgeRoute.cross T := by
  classical
  by_contra! closed
  have matchIn (i : I) (hi : i∈T) : ∃ j∈T,Adj E i j := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<(nb E i).card by rw [one];decide)
    have adj := (mem_nb _ _ _).mp hj
    by_cases jt : j∈T
    · exact ⟨j,jt,adj⟩
    · exact (closed _ adj.2 (SmallEdgeRoute.in_cross T hi jt)).elim
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨j,hj,ij⟩ := matchIn i hi
  obtain ⟨k,hk,ki,kj⟩ : ∃ k∈T,k≠i ∧ k≠j := by
    by_contra! none
    have sub : T⊆{i,j} := by intro z hz;by_cases e : z=i;simpa [e];exact mem_insert_of_mem (mem_singleton.mpr (none z hz e))
    have b := card_le_card sub
    rw [card_pair ij.1] at b;omega
  have eq : T={i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj,hk])
    rw [tr,card_insert_of_notMem (by simp [ij.1,ki.symm]),card_pair kj.symm]
  obtain ⟨z,hz,kz⟩ := matchIn k hk
  have loc : z=i ∨ z=j ∨ z=k := by simpa [eq] using hz
  rcases loc with rfl|rfl|rfl
  · exact kj (TwoMatchCut.eq_of_edges E one z k j (RegularSixEdges.symm.mp kz) ij)
  · exact ki (TwoMatchCut.eq_of_edges E one z k i (RegularSixEdges.symm.mp kz) (RegularSixEdges.symm.mp ij))
  · exact kz.1 rfl

theorem permSide (A : Set Perm) (E F : Family) (eo : E∈classes A) (fo : F∈classes A)
    (deg : ∀ x,(nb (E∪F) x).card=2) (T : Edge) (tr : T.card=3) (free : Indep (E∪F) T)
    (b : A) : T.image b.val=T ∨ T.image b.val=Tᶜ := by
  obtain ⟨K,_,rfl⟩ := mem_image.mp eo
  obtain ⟨L,_,rfl⟩ := mem_image.mp fo
  have pull (i j : I) (e : Adj (orbitEdges A K∪orbitEdges A L) (b.val i) (b.val j)) :
      Adj (orbitEdges A K∪orbitEdges A L) i j := by
    rcases mem_union.mp e.2 with h|h
    · have a := (action_adj A K b i j).mp ⟨e.1,h⟩
      exact ⟨a.1,mem_union_left _ a.2⟩
    · have a := (action_adj A L b i j).mp ⟨e.1,h⟩
      exact ⟨a.1,mem_union_right _ a.2⟩
  apply only_sides _ 2 deg (by decide) T _ tr ((card_image_of_injective _ b.val.injective).trans tr) free
  rintro i hi j hj e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  exact free _ hr _ hq (pull _ _ e)

theorem all_cross (A : Set Perm) (T : Edge)
    (inv : ∀ b : A,T.image b.val=T ∨ T.image b.val=Tᶜ)
    (E : Family) (he : E∈classes A) (hit : ∃ U∈E,U∈SmallEdgeRoute.cross T) :
    E⊆SmallEdgeRoute.cross T := by
  classical
  have backCross (b : A) (K : Edge) (hK : K∈SmallEdgeRoute.cross T) : back b K∈SmallEdgeRoute.cross T := by
    obtain ⟨x,hx,r⟩ := mem_biUnion.mp hK
    obtain ⟨y,hy,rfl⟩ := mem_image.mp r
    have key (z : I) : z∈T.image b.val ↔ b.val.symm z∈T := by
      constructor
      · intro h;obtain ⟨u,hu,rfl⟩ := mem_image.mp h;simpa using hu
      · exact fun h => mem_image.mpr ⟨b.val.symm z,h,b.val.apply_symm_apply _⟩
    have ghost : back b ({x,y}:Edge)={b.val.symm x,b.val.symm y} := by simp [back,push]
    rw [ghost]
    obtain side|side := inv b
    · rw [side] at key
      exact SmallEdgeRoute.in_cross T ((key _).mp hx) (fun t => (mem_compl.mp hy) ((key _).mpr t))
    · rw [side] at key
      have xx : b.val.symm x∉T := fun t => (mem_compl.mp ((key _).mpr t)) hx
      have yy : b.val.symm y∈T := (key _).mp hy
      simpa [Finset.pair_comm] using SmallEdgeRoute.in_cross T yy xx
  obtain ⟨K,hk,cr⟩ := hit
  have eq := (member A E he K hk).2
  intro V hv
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp (show V∈orbitEdges A K from eq ▸ hv)
  clear hv
  induction w with
  | nil => simpa using cr
  | cons b w ih => rw [pre_cons];exact backCross b _ ih

theorem separate (A : Set Perm) (E F G : Family) (eo : E∈classes A) (fo : F∈classes A) (go : G∈classes A)
    (ef : E≠F) (eg : E≠G) (fg : F≠G)
    (me : ∀ i,(nb E i).card=1) (mf : ∀ i,(nb F i).card=1) (mg : ∀ i,(nb G i).card=1) :
    ∃ T : Edge,T.card=3 ∧ SmallEdgeRoute.cross T⊆E∪F∪G := by
  have dis := OrbitPairClasses.disjoint A
  have d1 : Disjoint E F := dis eo fo ef
  have d2 : Disjoint E G := dis eo go eg
  have d3 : Disjoint F G := dis fo go fg
  obtain ⟨deg,T,tr,free⟩ := TwoMatchCut.bipart E F d1 me mf
  have valid (U : Edge) (hu : U∈E∪F) : U.card=2 := by
    rcases mem_union.mp hu with h|h
    · exact (member A E eo U h).1
    · exact (member A F fo U h).1
  have first := IndependentTriple.cross_all (E∪F) valid 2 deg T tr free
  have third := all_cross A T (permSide A E F eo fo deg T tr free) G go (crossing G mg T tr)
  have stored : E∪F∪G⊆SmallEdgeRoute.cross T := union_subset first third
  have ct (X : Family) (h : X∈classes A) (deg : ∀ i,(nb X i).card=1) : X.card=3 :=
    OrbitDegrees.grade X (fun U hu => (member A X h U hu).1) 1 deg
  refine ⟨T,tr,?_⟩
  apply le_of_eq (eq_of_subset_of_card_le stored ?_).symm
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d2,d3⟩),card_union_of_disjoint d1,ct _ eo me,ct _ fo mf,ct _ go mg]
  exact SmallEdgeRoute.cross_bound T tr

#print axioms separate
end ThreeMatchObstruction
