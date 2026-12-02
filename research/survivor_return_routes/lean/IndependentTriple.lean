import RegularSixEdges
import SmallEdgeRoute

/-! Compression on an independent triple uses either the physical matching
color or one move to the side split by the rank-five gate. -/
namespace IndependentTriple
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem cross_all (E : Family) (valid : ∀ U∈E,U.card=2) (d : ℕ)
    (reg : ∀ x,(nb E x).card=d) (T : Edge) (tc : T.card=3) (free : Indep E T) : E⊆SmallEdgeRoute.cross T := by
  intro U hu
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (valid U hu)
  have opp := opposing E d reg T tc free x y ⟨ne,hu⟩
  by_cases hx : x∈T
  · exact SmallEdgeRoute.in_cross T hx (opp.mp hx)
  · have hy : y∈T := by by_contra h;exact hx (opp.mpr h)
    simpa [Finset.pair_comm] using SmallEdgeRoute.in_cross T hy hx

theorem matching (E : Family) (T : Edge) (tc : T.card=3) (free : Indep E T)
    (one : ∀ x,(nb E x).card=1) :
    ∃ c : I → T, Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ Adj E x y := by
  classical
  have opp := opposing E 1 one T tc free
  choose mate nb_eq using fun x : I => card_eq_one.mp (one x)
  have edge (x : I) : Adj E x (mate x) := (mem_nb _ _ _).mp (nb_eq x ▸ mem_singleton_self _)
  have uniq (x y : I) (h : Adj E x y) : y=mate x := by
    have mem := (mem_nb _ _ _).mpr h
    rwa [nb_eq x,mem_singleton] at mem
  have side (x : I) (hx : x∉T) : mate x∈T := by by_contra h;exact hx ((opp _ _ (edge x)).mpr h)
  let c (x : I) : T := if hx : x∈T then ⟨x,hx⟩ else ⟨mate x,side x hx⟩
  refine ⟨c,fun i => ⟨i.val,by simp [c,i.property]⟩,?_⟩
  intro x y eq
  have same := congrArg Subtype.val eq
  by_cases hx : x∈T <;> by_cases hy : y∈T <;> simp [c,hx,hy] at same
  · exact Or.inl same
  · exact Or.inr (same ▸ RegularSixEdges.symm.mp (edge y))
  · exact Or.inr (same ▸ edge x)
  · apply Or.inl
    have h1 := uniq (mate x) x (RegularSixEdges.symm.mp (edge x))
    have h2 := uniq (mate y) y (RegularSixEdges.symm.mp (edge y))
    rw [same] at h1;exact h1.trans h2.symm

theorem gate_side (T : Edge) (tc : T.card=3) (s : I → I) (rank : (univ.image s).card=5) :
    ∃ V : Edge,(V=T ∨ V=Tᶜ) ∧ V.image s≠T ∧ V.image s≠Tᶜ := by
  classical
  by_contra! all
  have decideSide (V : Edge) (hv : V=T ∨ V=Tᶜ) : V.image s=T ∨ V.image s=Tᶜ := by
    by_cases eq : V.image s=T
    · exact Or.inl eq
    · exact Or.inr (all V hv eq)
  have split : univ.image s=T.image s∪Tᶜ.image s := by rw [←image_union];simp
  have cc : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  rw [split] at rank
  rcases decideSide T (Or.inl rfl) with h|h <;>
    rcases decideSide Tᶜ (Or.inr rfl) with g|g <;>
    rw [h,g] at rank <;> try simp [tc,cc,union_comm] at rank
  all_goals omega

theorem swap_side (A : Set Perm) (K T : Edge) (tc : T.card=3)
    (free : Indep (orbitEdges A K) T) (d : ℕ) (reg : ∀ x,(nb (orbitEdges A K) x).card=d)
    (many : 2≤d) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j) :
    ∃ b : A,T.image b.val=Tᶜ := by
  classical
  have prop : T≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  obtain ⟨x,hx,b,out⟩ := WeightedBallGrowth.full_can_leave (action A) reach T (card_pos.mp (by omega)) prop
  have other : Indep (orbitEdges A K) (T.image b.val) := by
    rintro j hj t ht e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact free p hp q hq ((action_adj A K b p q).mp e)
  have c : (T.image b.val).card=3 := (card_image_of_injective _ b.val.injective).trans tc
  obtain same|diff := only_sides _ d reg many T _ tc c free other
  · exact (out (same ▸ mem_image_of_mem b.val hx)).elim
  · exact ⟨b,diff⟩

#print axioms matching
#print axioms swap_side
end IndependentTriple
