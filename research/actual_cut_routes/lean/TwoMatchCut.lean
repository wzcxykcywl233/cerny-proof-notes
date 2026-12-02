import RegularSixEdges

/-! The union of two disjoint matchings on six labels admits an independent
triple. Its two independent sides are the unique partition into two triples. -/
namespace TwoMatchCut
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem neigh_union (A B : Family) (x : I) : nb (A∪B) x=nb A x∪nb B x := by
  ext y
  simp only [mem_union,mem_nb,Adj,mem_union]
  tauto

theorem eq_of_edges (A : Family) (one : ∀ x,(nb A x).card=1) (x y z : I)
    (xy : Adj A x y) (xz : Adj A x z) : y=z :=
  card_le_one.mp (one x).le _ ((mem_nb _ _ _).mpr xy) _ ((mem_nb _ _ _).mpr xz)

theorem bipart (A B : Family) (dis : Disjoint A B)
    (ma : ∀ x,(nb A x).card=1) (mb : ∀ x,(nb B x).card=1) :
    (∀ x,(nb (A∪B) x).card=2) ∧ ∃ T : Edge,T.card=3 ∧ Indep (A∪B) T := by
  classical
  let G := A∪B
  have deg (i : I) : (nb G i).card=2 := by
    have dd : Disjoint (nb A i) (nb B i) := by
      apply disjoint_left.mpr
      intro j ha hb
      exact disjoint_left.mp dis ((mem_nb _ _ _).mp ha).2 ((mem_nb _ _ _).mp hb).2
    rw [show G=A∪B from rfl,neigh_union,card_union_of_disjoint dd,ma,mb]
  refine ⟨deg,?_⟩
  have enter (i j : I) (e : Adj G i j) : Adj A i j ∨ Adj B i j := by
    obtain a|b := mem_union.mp e.2
    · exact Or.inl ⟨e.1,a⟩
    · exact Or.inr ⟨e.1,b⟩
  have triangle (a b c : I) (ab : Adj G a b) (bc : Adj G b c) (ca : Adj G c a) : False := by
    have abn := ab.1;have bcn := bc.1;have can := ca.1
    rcases enter _ _ ab with h|h <;> rcases enter _ _ bc with g|g <;> rcases enter _ _ ca with e|e
    all_goals first
      | exact can ((eq_of_edges A ma b a c (RegularSixEdges.symm.mp h) g).symm)
      | exact can ((eq_of_edges B mb b a c (RegularSixEdges.symm.mp h) g).symm)
      | exact abn ((eq_of_edges A ma c b a (RegularSixEdges.symm.mp g) e).symm)
      | exact abn ((eq_of_edges B mb c b a (RegularSixEdges.symm.mp g) e).symm)
      | exact bcn ((eq_of_edges A ma a c b (RegularSixEdges.symm.mp e) h).symm)
      | exact bcn ((eq_of_edges B mb a c b (RegularSixEdges.symm.mp e) h).symm)
  let a : I := 0
  let U : Edge := (insert a (nb G a))ᶜ
  have alo : a∉nb G a := fun h => ((mem_nb _ _ _).mp h).1 rfl
  have uc : U.card=3 := by rw [show U=(insert a (nb G a))ᶜ from rfl,card_compl,card_insert_of_notMem alo,deg,Fintype.card_fin]
  have noEdge (z : I) (hz : z∈U) : z≠a ∧ ¬Adj G a z := by simpa [U,mem_nb] using hz
  obtain ⟨u,v,uv,bad,hu,hv⟩ : ∃ u v : I,u≠v ∧ ¬Adj G u v ∧ u∈U ∧ v∈U := by
    by_contra! all
    obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp uc
    have incl (x : I) (xx : x∈({i,j,k}:Edge)) : x∈U := eq ▸ xx
    have step (x y : I) (n : x≠y) (hx : x∈U) (hy : y∈U) : Adj G x y := by by_contra no;exact all x y n no hx hy
    exact triangle i j k (step _ _ ij (incl i (by simp)) (incl j (by simp)))
      (step _ _ jk (incl j (by simp)) (incl k (by simp))) (step _ _ ik.symm (incl k (by simp)) (incl i (by simp)))
  obtain ⟨ua,au⟩ := noEdge _ hu
  obtain ⟨va,av⟩ := noEdge _ hv
  refine ⟨{a,u,v},by simp [ua.symm,va.symm,uv],?_⟩
  intro x hx y hy edge
  have xu : x=a ∨ x=u ∨ x=v := by simpa using hx
  have yu : y=a ∨ y=u ∨ y=v := by simpa using hy
  rcases xu with rfl|rfl|rfl <;> rcases yu with rfl|rfl|rfl <;> first
    | exact edge.1 rfl
    | exact au edge
    | exact av edge
    | exact bad edge
    | exact au (RegularSixEdges.symm.mp edge)
    | exact av (RegularSixEdges.symm.mp edge)
    | exact bad (RegularSixEdges.symm.mp edge)

#print axioms bipart
end TwoMatchCut
