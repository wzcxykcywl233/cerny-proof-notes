import ParamEdgeRoute

/-! One full move of a triple adds a second target triangle. Their union
contains at least five edges, leaving at most ten possible misses. -/
namespace ExpandedEdgeTarget
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix

theorem ten (T V : Edge) (tc : T.card=3) (vc : V.card=3) (ne : T≠V) :
    ((univ : Edge).powersetCard 2\(T.powersetCard 2 ∪ V.powersetCard 2)).card≤10 := by
  have iht : (T∩V).card≤2 := by
    have sub : T∩V⊆T := inter_subset_left
    have strict : T∩V⊂T := ssubset_of_subset_of_ne sub (by
      intro eq;apply ne
      apply eq_of_subset_of_card_le _ (by omega)
      rw [←eq];exact inter_subset_right)
    have small := card_lt_card strict;omega
  have ieq : T.powersetCard 2 ∩ V.powersetCard 2=(T∩V).powersetCard 2 := by
    ext E;simp only [mem_inter,mem_powersetCard,subset_inter_iff];tauto
  have ub : (T.powersetCard 2 ∩ V.powersetCard 2).card≤1 := by
    rw [ieq,card_powersetCard];exact Nat.choose_le_choose _ iht
  have count := card_union_add_card_inter (T.powersetCard 2) (V.powersetCard 2)
  rw [card_powersetCard,card_powersetCard,tc,vc] at count
  have sub : T.powersetCard 2 ∪ V.powersetCard 2⊆(univ : Edge).powersetCard 2 := by
    intro U hu
    rcases mem_union.mp hu with h|h <;> exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  rw [card_sdiff_of_subset sub,card_powersetCard,card_univ,Fintype.card_fin]
  norm_num [Nat.choose] at count ⊢
  omega

theorem exit (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (K T : Edge) (kc : K.card=2) (tc : T.card=3) (hit : ∃ U∈orbitEdges A K,U⊆T) :
    ∃ w : List A,cost p w≤11*C+6*D ∧ pre A K w⊆T := by
  classical
  have proper : T≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  obtain ⟨i,hi,b,out⟩ := full_can_leave (action A) reach T (card_pos.mp (by omega)) proper
  let V := T.image b.val
  have vc : V.card=3 := (card_image_of_injective _ b.val.injective).trans tc
  have ne : T≠V := by intro eq;exact out (eq ▸ mem_image_of_mem b.val hi)
  let S := (univ : Edge).powersetCard 2 \ (T.powersetCard 2 ∪ V.powersetCard 2)
  let goal (U : Edge) := U⊆T ∨ U⊆V
  obtain ⟨u,ul,g⟩ := ParamEdgeRoute.to_predicate A p cheap C D 10 cp fp chain K goal S
    (fun U hu => (mem_powersetCard.mp (mem_sdiff.mp hu).1).2) (ten T V tc vc ne) (by
      intro U hu hg
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(size _ _ _ hu).trans kc⟩,?_⟩
      intro z;rcases mem_union.mp z with h|h
      · exact hg (Or.inl (mem_powersetCard.mp h).1)
      · exact hg (Or.inr (mem_powersetCard.mp h).1)) (by
      obtain ⟨U,hu,ut⟩ := hit;exact ⟨U,hu,Or.inl ut⟩)
  change cost p u≤10*C+5*D at ul
  rcases g with ok|ok
  · exact ⟨u,by omega,ok⟩
  · refine ⟨b::u,by simp;have := fp b;omega,?_⟩
    intro j hj
    have old : b.val j∈pre A K u := (mem_pre A K u (b.val j)).mpr ((mem_pre A K (b::u) j).mp hj)
    have inV := ok old
    obtain ⟨z,hz,eq⟩ := mem_image.mp inV
    exact b.val.injective eq ▸ hz

#print axioms exit
end ExpandedEdgeTarget
