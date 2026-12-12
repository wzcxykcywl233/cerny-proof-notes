import Majority

/-! If half the labels are independent, either all such sets share a
label or equality holds throughout the union/intersection argument.
In both cases there is a proper, nonzero counting constraint. -/
namespace LongReturns.CommonCore
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] (R : I → I → Prop)

def Coherent (C U : Finset I) : Prop :=
  C ⊆ U ∧ ∀ i∈C,∀ j∈U,i≠j → ¬ R i j ∧ ¬ R j i

omit [Fintype I] in
theorem extend {k : ℕ} (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    {C U X : Finset I} (ok : Coherent R C U) (xc : X.card=k) (ind : Independent R X) :
    Coherent R (C∩X) (U∪X) ∧ C.card+U.card ≤ (C∩X).card+(U∪X).card := by
  have mixed : Independent R (C ∪ (X ∩ U)) := by
    intro i hi j hj ne
    have sub : C ∪ (X ∩ U) ⊆ U := union_subset ok.1 inter_subset_right
    rcases mem_union.mp hi with ci|xi
    · exact (ok.2 i ci j (sub hj) ne).1
    rcases mem_union.mp hj with cj|xj
    · exact (ok.2 j cj i (mem_inter.mp xi).2 ne.symm).2
    exact ind i (mem_inter.mp xi).1 j (mem_inter.mp xj).1 ne
  have upper:=cap _ mixed
  have same : C∩(X∩U)=C∩X := by
    ext i
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,ok.1 h.1⟩⟩
  have a:=card_union_add_card_inter C (X∩U)
  rw [same] at a
  have b:=card_union_add_card_inter U X
  rw [inter_comm U X] at b
  refine ⟨⟨inter_subset_right.trans subset_union_right,?_⟩,by omega⟩
  intro i hi j hj ne
  rcases mem_union.mp hj with ju|jx
  · exact ok.2 i (mem_inter.mp hi).1 j ju ne
  exact ⟨ind _ (mem_inter.mp hi).2 _ jx ne,ind _ jx _ (mem_inter.mp hi).2 ne.symm⟩

theorem tight (k : ℕ) (n : Fintype.card I=2*k)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    (miss : ∀ i : I,∃ X : Finset I,X.card=k ∧ Independent R X ∧ i∉X)
    (C U : Finset I) (ok : Coherent R C U) : C.card+U.card≤2*k := by
  suffices aux : ∀ m : ℕ,∀ C U : Finset I,C.card≤ m → Coherent R C U → C.card+U.card≤2*k from
    aux C.card C U le_rfl ok
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro C U cm cu
    by_cases pos : C.Nonempty
    · obtain ⟨i,ic⟩:=pos
      obtain ⟨X,xc,ind,out⟩:=miss i
      obtain ⟨next,le⟩:=extend R cap cu xc ind
      have lt : (C∩X).card<C.card := card_lt_card ⟨inter_subset_left,fun h => out (mem_inter.mp (h ic)).2⟩
      exact le.trans (ih _ (lt.trans_le cm) _ _ le_rfl next)
    · rw [not_nonempty_iff_eq_empty.mp pos,card_empty,zero_add,←n]
      exact card_le_univ _

theorem balanced (k : ℕ) (lo : 2≤k) (n : Fintype.card I=2*k)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k) :
    ∃ (D : Finset I) (j : ℕ), 0<j ∧ j<k ∧ ∀ X : Finset I,X.card=k → Independent R X → (X∩D).card=j := by
  classical
  by_cases miss : ∀ i : I,∃ X : Finset I,X.card=k ∧ Independent R X ∧ i∉X
  swap
  · push Not at miss
    obtain ⟨i,all⟩:=miss
    refine ⟨{i},1,by decide,lo,fun X xc ind => ?_⟩
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (all X xc ind)),card_singleton]
  obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,ac,ai,ni⟩:=miss i
  by_cases varied : ∃ B : Finset I,B.card=k ∧ Independent R B ∧ A≠B ∧ (A∩B).Nonempty
  swap
  · obtain ⟨x,xa⟩:=card_pos.mp (show 0<A.card by omega)
    refine ⟨{x,i},1,by decide,lo,?_⟩
    intro X xc ind
    by_cases eq : X=A
    · subst X
      have singleton : A∩{x,i}={x} := by
        ext y
        simp only [mem_inter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨hy,h|rfl⟩;exact h;contradiction
        · rintro rfl;exact ⟨xa,Or.inl rfl⟩
      rw [singleton,card_singleton]
    have d : Disjoint A X := by
      by_contra fail
      exact varied ⟨X,xc,ind,Ne.symm eq,not_disjoint_iff_nonempty_inter.mp fail⟩
    have eqc : X=Aᶜ := eq_of_subset_of_card_le (fun _ h => mem_compl.mpr (disjoint_right.mp d h))
      (by rw [card_compl];omega)
    have xi : x∉X := disjoint_left.mp d xa
    have ii : i∈X := eqc.symm ▸ mem_compl.mpr ni
    have singleton : X∩{x,i}={i} := by
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hy,rfl|h⟩;contradiction;exact h
      · rintro rfl;exact ⟨ii,Or.inr rfl⟩
    rw [singleton,card_singleton]
  obtain ⟨B,bc,bi,diff,inter⟩:=varied
  let C:=A∩B
  let U:=A∪B
  have ok : Coherent R C U := (extend R cap (C:=A) (U:=A)
    ⟨Subset.rfl,fun a ha b hb ne => ⟨ai _ ha _ hb ne,ai _ hb _ ha ne.symm⟩⟩ bc bi).1
  have lt : C.card<k := by
    rw [←ac]
    exact card_lt_card ⟨inter_subset_left,fun h =>
      diff (eq_of_subset_of_card_le (h.trans inter_subset_right) (by omega))⟩
  have pos : 0<C.card := card_pos.mpr inter
  have total : U.card+C.card=2*k := by
    unfold U C
    rw [card_union_add_card_inter,ac,bc];omega
  refine ⟨U \ C,k-C.card,by omega,by omega,?_⟩
  intro X xc ind
  obtain ⟨cu,inc⟩:=extend R cap ok xc ind
  have bound:=tight R k n cap miss _ _ cu
  have m:=card_union_add_card_inter U X
  have eq : X∩(U \ C)=(U∩X) \ (C∩X) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset (inter_subset_inter_right ok.1)]
  omega

#print axioms balanced
end LongReturns.CommonCore
