import ThreeMatchObstruction
import DefectOneConnectivity

/-! A connected two-point orbit on six transitive labels leaves at most
two other pair orbits. Three matching orbits would disconnect it. -/
namespace ConnectedClassCount
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges OrbitPairClasses

def Connected (E : Family) : Prop :=
  ∀ U : Edge,U.Nonempty → U≠univ → ∃ x∈U,∃ y∉U,Adj E x y

theorem many (E : Family) (valid : ∀ U∈E,U.card=2) (non : E.Nonempty)
    (connected : Connected E) (d : ℕ) (positive : 0<d) (reg : ∀ x,(nb E x).card=d) : 2≤d := by
  by_contra! lo
  have one (x : I) : (nb E x).card=1 := by rw [reg];omega
  obtain ⟨K,hk⟩ := non
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (valid K hk)
  have proper : ({i,j}:Edge)≠univ := by intro eq;have sz := card_pair ij;rw [eq,card_univ,Fintype.card_fin] at sz;omega
  obtain ⟨x,hx,y,hy,adj⟩ := connected {i,j} (by simp) proper
  have ab : Adj E i j := ⟨ij,hk⟩
  rcases (show x=i ∨ x=j by simpa using hx) with rfl|rfl
  · exact hy (by rw [TwoMatchCut.eq_of_edges E one x y j adj ab];simp)
  · exact hy (by rw [TwoMatchCut.eq_of_edges E one x y i adj (RegularSixEdges.symm.mp ab)];simp)

theorem count (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (E : Family) (eo : E∈classes A) (connected : Connected E) : (classes A).card≤3 := by
  classical
  by_contra! large
  let R := (classes A).erase E
  have rc : R.card+1=(classes A).card := card_erase_add_one eo
  obtain ⟨W,sw,sz⟩ := exists_subset_card_eq (show 3≤R.card by omega)
  obtain ⟨F,G,H,fg,fh,gh,eq⟩ := card_eq_three.mp sz
  have ff : F∈R := sw (eq ▸ (by simp))
  have gg : G∈R := sw (eq ▸ (by simp))
  have hh : H∈R := sw (eq ▸ (by simp))
  obtain ⟨fe,fo⟩ := mem_erase.mp ff
  obtain ⟨ge,go⟩ := mem_erase.mp gg
  obtain ⟨he,ho⟩ := mem_erase.mp hh
  obtain ⟨d,dp,de,dsize⟩ := OrbitDegrees.positive A reach E eo
  obtain ⟨a,ap,da,asize⟩ := OrbitDegrees.positive A reach F fo
  obtain ⟨b,bp,db,bsize⟩ := OrbitDegrees.positive A reach G go
  obtain ⟨c,cp,dc,csize⟩ := OrbitDegrees.positive A reach H ho
  have big := many E (fun U hu => (member A E eo U hu).1) (nonempty A E eo) connected d dp de
  have subset : ({E,F,G,H} : Finset Family)⊆classes A := by simp [insert_subset_iff,eo,fo,go,ho]
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun U : Family => U.card) subset (by simp)
  rw [OrbitPairClasses.total] at bound
  simp only [sum_insert (show E∉({F,G,H}:Finset Family) by simp [fe.symm,ge.symm,he.symm]),
    sum_insert (show F∉({G,H}:Finset Family) by simp [fg,fh]),sum_insert (show G∉({H}:Finset Family) by simp [gh]),sum_singleton] at bound
  have ea : a=1 := by omega
  have eb : b=1 := by omega
  have ec : c=1 := by omega
  obtain ⟨T,tc,across⟩ := ThreeMatchObstruction.separate A F G H fo go ho fg fh gh
    (ea ▸ da) (eb ▸ db) (ec ▸ dc)
  have proper : T≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  obtain ⟨x,hx,y,hy,edge⟩ := connected T (card_pos.mp (by omega)) proper
  have inall := across (SmallEdgeRoute.in_cross T hx hy)
  rcases mem_union.mp inall with h|h
  · rcases mem_union.mp h with h|h
    · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo fo fe.symm) edge.2 h
    · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo go ge.symm) edge.2 h
  · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo ho he.symm) edge.2 h

theorem synchronize (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (s : I → I) (rank : (univ.image s).card=5) (x y : I) (xy : x≠y) (hit : s x=s y)
    (connected : Connected (orbitEdges A {x,y})) :
    ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w := by
  apply DefectOneConnectivity.merge (action A) s (fun a => a.val.injective) reach (by rw [rank,Fintype.card_fin]) x y xy hit
  intro T tn tp
  obtain ⟨i,hi,j,hj,ed⟩ := connected T tn tp
  obtain ⟨w,eq⟩ := (mem_orb _ _ _).mp ed.2
  refine ⟨i,hi,j,hj,w,?_⟩
  have sub : ({(action A).evalFrom i w,(action A).evalFrom j w}:Edge)⊆{x,y} := by
    apply insert_subset_iff.mpr
    exact ⟨(mem_pre _ _ _ _).mp (eq ▸ (show i∈({i,j}:Edge) by simp)),
      singleton_subset_iff.mpr ((mem_pre _ _ _ _).mp (eq ▸ (show j∈({i,j}:Edge) by simp)))⟩
  apply eq_of_subset_of_card_le sub
  obtain ⟨g,hg⟩ := eval_perm A w
  rw [card_pair xy,hg,hg,card_pair (g.injective.ne ed.1)]

#print axioms count
#print axioms synchronize
end ConnectedClassCount
