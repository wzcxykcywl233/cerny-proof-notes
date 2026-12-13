import GenSpread
import LargeOrbit

/-! Derive the partition into short-return orbits from the automaton.
Each orbit uses at least k spare states. The remaining slack, plus one,
bounds the smaller radius at which every orbit stays transitive. -/
namespace LongReturns.OrbitFee
open Finset SaturatedRows OrbitWindow SplitWindow Window55
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem orbitPartition (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (nt : ¬Trans M e c k) :
    ∃ P : Finset (Finset I), 2≤P.card ∧ (∀ i,∃ U∈P,i∈U) ∧
      (∀ U∈P,∀ V∈P,U≠V → Disjoint U V) ∧ (∀ U∈P,Cell M e c k U) ∧
      (∀ U∈P,U≠univ) := by
  classical
  let D:=action M e c k
  let O (x : I) := univ.filter (fun y => ∃ w : List (Letter α k),D.evalFrom x w=y)
  have self (x : I) : x∈O x := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have inv (x : I) : Invar M e c k (O x) := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro y hy g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have stable (x y : I) (w : List (Letter α k)) : D.evalFrom x w∈O y ↔ x∈O y := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (inv y g.val g.property _).trans ih
  have subset (x y : I) (h : x∈O y) : O x ⊆ O y := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact (stable x y w).mpr h
  have eq (x y : I) (h : x∈O y) : O x=O y := by
    refine Subset.antisymm (subset _ _ h) (subset _ _ ?_)
    obtain ⟨w,hw⟩:=(mem_filter.mp h).2
    exact (stable y x w).mp (by rw [hw];exact self x)
  have cell (x : I) : Cell M e c k (O x) := by
    refine ⟨⟨x,self x⟩,inv x,?_⟩
    intro i hi j hj
    exact (mem_filter.mp (show j∈O i by rw [eq i x hi];exact hj)).2
  let P:=univ.image O
  have mem (x : I) : O x∈P := mem_image_of_mem O (mem_univ x)
  have proper (x : I) : O x≠univ := by
    intro he
    apply nt
    intro i j
    exact (cell x).2.2 i (he ▸ mem_univ _) j (he ▸ mem_univ _)
  refine ⟨P,?_,fun x => ⟨O x,mem x,self x⟩,?_,?_,?_⟩
  · unfold OrbitWindow.Trans at nt
    push Not at nt
    obtain ⟨x,y,bad⟩:=nt
    have ne : O x≠O y := by
      intro same
      obtain ⟨w,h⟩:=(mem_filter.mp (show y∈O x by rw [same];exact self y)).2
      exact bad w h
    have sub : ({O x,O y} : Finset (Finset I)) ⊆ P :=
      insert_subset (mem x) (singleton_subset_iff.mpr (mem y))
    simpa [card_pair ne] using card_le_card sub
  · intro U hu V hv ne
    obtain ⟨x,_,rfl⟩:=mem_image.mp hu
    obtain ⟨y,_,rfl⟩:=mem_image.mp hv
    exact disjoint_left.mpr (fun z h t => ne ((eq z x h).symm.trans (eq z y t)))
  · intro U hu
    obtain ⟨x,_,rfl⟩:=mem_image.mp hu
    exact cell x
  · intro U hu
    obtain ⟨x,_,rfl⟩:=mem_image.mp hu
    exact proper x

variable [Fintype Q] [DecidableEq Q]

theorem account (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (P : Finset (Finset I)) (cover : ∀ i,∃ U∈P,i∈U)
    (sep : ∀ U∈P,∀ V∈P,U≠V → Disjoint U V)
    (nonempty : ∀ U∈P,U.Nonempty) (proper : ∀ U∈P,U≠univ)
    (inv : ∀ U∈P,Invar M e c k U) :
    Fintype.card I + P.card*k ≤ Fintype.card Q ∧
    ∀ U∈P,(pool c U).card≤U.card+k+(Fintype.card Q-(Fintype.card I+P.card*k)) := by
  classical
  have labels : (∑ U∈P,U.card)=Fintype.card I := by
    have eq : P.biUnion id=univ := by
      apply eq_univ_of_forall
      intro i
      exact mem_biUnion.mpr (cover i)
    have pd : (P : Set (Finset I)).PairwiseDisjoint id := fun _ h _ t ne => sep _ h _ t ne
    simpa [eq] using (card_biUnion pd).symm
  have states : (∑ U∈P,(pool c U).card)=Fintype.card Q := by
    have eq : P.biUnion (pool c)=univ := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨U,hu,h⟩:=cover (c q)
      exact mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have pd : (P : Set (Finset I)).PairwiseDisjoint (pool c) := by
      intro U h V t ne
      exact disjoint_left.mpr (fun _ x y =>
        disjoint_left.mp (sep U h V t ne) (mem_filter.mp x).2 (mem_filter.mp y).2)
    simpa [eq] using (card_biUnion pd).symm
  let excess (U : Finset I):=(pool c U).card-(U.card+k)
  have total : Fintype.card Q=Fintype.card I+P.card*k+∑ U∈P,excess U := by
    have add (U : Finset I) (u : U∈P) : (pool c U).card=U.card+k+excess U := by
      have b:=grow M reach e c ei onto U (nonempty U u) (proper U u) k (inv U u)
      exact (Nat.add_sub_of_le b).symm
    rw [←states,sum_congr rfl add,sum_add_distrib,sum_add_distrib,labels,sum_const,smul_eq_mul]
  refine ⟨by omega,?_⟩
  intro U h
  have hU : excess U≤∑ V∈P,excess V:=single_le_sum (f:=excess) (fun _ _ => Nat.zero_le _) h
  change (pool c U).card-(U.card+k)≤_ at hU
  omega

theorem tightPartition (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (P : Finset (Finset I)) (cover : ∀ i,∃ U∈P,i∈U)
    (sep : ∀ U∈P,∀ V∈P,U≠V → Disjoint U V)
    (nonempty : ∀ U∈P,U.Nonempty) (proper : ∀ U∈P,U≠univ)
    (inv : ∀ U∈P,Invar M e c k U)
    (size : Fintype.card Q<Fintype.card I+P.card*k+l) :
    ∀ U∈P,Cell M e c l U := by
  obtain ⟨_,cap⟩:=account M reach e c ei onto k P cover sep nonempty proper inv
  intro U h
  have lim:=cap U h
  exact ⟨nonempty U h, fun w wl => inv U h w (wl.trans lk),
    tightOrbit M reach e c ei onto l k lk perm U (proper U h) (inv U h) (by omega)⟩

theorem orbitCount (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (nt : ¬Trans M e c k) :
    ∃ (m l : ℕ) (P : Finset (Finset I)),
      2≤ m ∧ Fintype.card I + m*k ≤ Fintype.card Q ∧
      l = min k (Fintype.card Q - (Fintype.card I + m*k) + 1) ∧ P.card=m ∧
      (∀ i,∃ U∈P,i∈U) ∧ (∀ U∈P,∀ V∈P,U≠V → Disjoint U V) ∧
      (∀ U∈P,Cell M e c l U) ∧ (∀ U∈P,Cell M e c k U) := by
  obtain ⟨P,multi,cover,sep,cells,proper⟩:=orbitPartition M e c k perm nt
  have ne (U : Finset I) (h : U∈P) := (cells U h).1
  have inv (U : Finset I) (h : U∈P) := (cells U h).2.1
  obtain ⟨budget,_⟩:=account M reach e c ei onto k P cover sep ne proper inv
  refine ⟨P.card,min k (Fintype.card Q - (Fintype.card I + P.card*k) + 1),P,multi,budget,rfl,rfl,cover,sep,?_,cells⟩
  by_cases cheap : k≤Fintype.card Q - (Fintype.card I + P.card*k) + 1
  · rw [min_eq_left cheap]
    exact cells
  apply tightPartition M reach e c ei onto _ k (min_le_left _ _) perm P cover sep ne proper inv
  omega

#print axioms orbitPartition
#print axioms account
#print axioms tightPartition
#print axioms orbitCount
end LongReturns.OrbitFee
