import ThirteenFrontier

/-! Hajnal's intersection bound. For any nonempty family of maximum
independent sets of size k, the order of the union plus the order
of the intersection is at least 2k. -/
namespace LongReturns.CommonCore
open Finset ChromaticFive

section
variable {I : Type*} [DecidableEq I]

def Independent (R : I → I → Prop) (X : Finset I) : Prop :=
  ∀ x∈X,∀ y∈X,x≠y → ¬R x y

theorem hajnal (R : I → I → Prop) (k : ℕ)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    (F : Finset (Finset I)) (non : F.Nonempty)
    (good : ∀ X∈F,X.card=k ∧ Independent R X) :
    ∃ C U : Finset I, (∀ i,i∈C ↔ ∀ X∈F,i∈X) ∧
      (∀ i,i∈U ↔ ∃ X∈F,i∈X) ∧ 2*k≤C.card+U.card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (not_nonempty_empty non).elim
  | @insert X F fresh ih =>
    obtain ⟨size,ind⟩ := good X (mem_insert_self _ _)
    by_cases prev : F.Nonempty
    swap
    · have eq : F=∅ := not_nonempty_iff_eq_empty.mp prev
      subst F
      exact ⟨X,X,by simp,by simp,by omega⟩
    have older (Y) (hY : Y∈F) := good Y (mem_insert_of_mem hY)
    obtain ⟨C,U,all,someIn,large⟩ := ih prev older
    have sub : C⊆U := by
      obtain ⟨Y,hY⟩ := prev
      exact fun i hi => (someIn i).mpr ⟨Y,hY,(all i).mp hi Y hY⟩
    have mixed : Independent R (C ∪ (X ∩ U)) := by
      intro i hi j hj ne
      have inside : C ∪ (X ∩ U) ⊆ U := union_subset sub inter_subset_right
      rcases mem_union.mp hi with ci|xi
      · obtain ⟨Y,hY,yj⟩ := (someIn j).mp (inside hj)
        exact (older Y hY).2 i ((all i).mp ci Y hY) j yj ne
      rcases mem_union.mp hj with cj|xj
      · obtain ⟨Y,hY,yi⟩ := (someIn i).mp (mem_inter.mp xi).2
        exact (older Y hY).2 i yi j ((all j).mp cj Y hY) ne
      exact ind i (mem_inter.mp xi).1 j (mem_inter.mp xj).1 ne
    have upper := cap _ mixed
    have same : C ∩ (X ∩ U)=C ∩ X := by
      ext i
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sub h.1⟩⟩
    have left := card_union_add_card_inter C (X ∩ U)
    rw [same] at left
    have right := card_union_add_card_inter X U
    refine ⟨C ∩ X,X ∪ U,?_,?_,by omega⟩
    · intro i
      simp only [mem_inter,all,forall_mem_insert,and_comm]
    · intro i
      simp only [mem_union,someIn,exists_mem_insert]

end

theorem sharedSet {α Q : Type*} (M : DFA α Q) (B k r : ℕ) [NeZero r]
    (e : Fin r → Q) (ei : Function.Injective e) (kn : r<2*k) (next : PairIn M (k+1) B) :
    ∃ S : Finset (Fin r), min r (2*k-r)≤S.card ∧ ∀ x∈S, ∀ f : Fin k → Fin r, Function.Injective f →
      (∀ i j, i≠j → ¬Cheap M B (e (f i)) (e (f j))) → ∃ i,f i=x := by
  classical
  have positive : 0 < min r (2*k-r) := by have := NeZero.pos r; omega
  let R (x y : Fin r) := Cheap M B (e x) (e y)
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    let ix : Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,ne,cheap⟩ := next (fun i => e (ix.symm i).val)
      (fun _ _ eq => ix.symm.injective (Subtype.ext (ei eq)))
    exact ind _ (sub (ix.symm i).property) _ (sub (ix.symm j).property)
      (fun eq => ne (ix.symm.injective (Subtype.ext eq))) cheap
  let F := univ.filter (fun X : Finset (Fin r) => X.card=k ∧ Independent R X)
  have core : ∃ S : Finset (Fin r),min r (2*k-r)≤S.card ∧ ∀ x∈S,∀ X∈F,x∈X := by
    by_cases non : F.Nonempty
    · obtain ⟨C,U,all,_,large⟩ := hajnal R k cap F non (fun _ h => (mem_filter.mp h).2)
      have uc : U.card≤r := by simpa using U.card_le_univ
      exact ⟨C,by omega,fun x hx => (all x).mp hx⟩
    · exact ⟨univ,by simp,fun _ _ X hX => (non ⟨X,hX⟩).elim⟩
  obtain ⟨S,sz,each⟩ := core
  refine ⟨S,sz,?_⟩
  intro x hx f inj hard
  have member : univ.image f∈F := by
    refine mem_filter.mpr ⟨mem_univ _,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
    intro i hi j hj ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact hard _ _ (fun eq => ne (congrArg f eq))
  obtain ⟨i,_,eq⟩ := mem_image.mp (each x hx _ member)
  exact ⟨i,eq⟩

theorem shared {α Q : Type*} (M : DFA α Q) (B k r : ℕ) [NeZero r]
    (e : Fin r → Q) (ei : Function.Injective e) (kn : r<2*k) (next : PairIn M (k+1) B) :
    ∃ x : Fin r, ∀ f : Fin k → Fin r, Function.Injective f →
      (∀ i j, i≠j → ¬Cheap M B (e (f i)) (e (f j))) → ∃ i,f i=x := by
  obtain ⟨S,sz,each⟩ := sharedSet M B k r e ei kn next
  have pos := NeZero.pos r
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
  exact ⟨x,each x hx⟩

#print axioms hajnal
#print axioms sharedSet
#print axioms shared
end LongReturns.CommonCore
