import WeightedEdgeRoute

/-! A reusable price for inverse motion inside an arbitrary pool of B safe edges. -/
namespace ParamEdgeRoute
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix WeightedEdgeRoute

theorem to_predicate (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (C D B : ℕ) (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K : Edge) (goal : Edge → Prop) (S : Family) (legal : ∀ U∈S,U.card=2) (nS : S.card≤B)
    (outside : ∀ U∈orbitEdges A K,¬goal U → U∈S) (hit : ∃ U∈orbitEdges A K,goal U) :
    ∃ w : List A,cost p w≤B*C+((B+1)/2)*D ∧ goal (pre A K w) := by
  classical
  let E := orbitEdges A K
  let J := (B+1)/2
  have wsz (X : Family) (xs : X⊆S) : weight cheap X≤B+1 := by
    have one : (X.filter (FixedEdge cheap)).card≤1 := by
      apply card_le_one.mpr
      intro U hu V hv
      have edgeCard (Z) (hZ : Z∈X) : Z.card=2 := legal Z (xs hZ)
      exact fixed_unique cheap chain U V (edgeCard _ (mem_filter.mp hu).1) (edgeCard _ (mem_filter.mp hv).1)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hh := card_le_card xs
    unfold weight;omega
  have solve (m : ℕ) : ∀ (X : Family) (s j : ℕ),B+1-X.card≤ m → K∈X → X⊆E → j≤J+1 →
      (∀ U∈X,∃ w : List A,cost p w≤ s ∧ pre A K w=U) →
      (∀ Y : Family,X⊆Y → Y⊆S → StableEdges cheap Y → 2*j≤weight cheap Y) →
      s+(B+1-X.card)*C+(J+1-j)*D≤B*C+J*D → ∃ w : List A,cost p w≤B*C+J*D ∧ goal (pre A K w) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X s j fuel start inside jcap paid history budget
      by_cases good : ∃ U∈X,goal U
      · obtain ⟨U,hU,hr⟩ := good
        obtain ⟨w,hl,eq⟩ := paid _ hU
        exact ⟨w,by omega,eq ▸ hr⟩
      have xs : X⊆S := fun U hu => outside U (inside hu) (fun ut => good ⟨U,hu,ut⟩)
      have maxX : X.card≤B := (card_le_card xs).trans nS
      cases m with
      | zero => omega
      | succ m =>
        have miss : ∃ U∈orbitEdges A K,U∉X := by
          obtain ⟨U,he,hr⟩ := hit; exact ⟨U,he,fun hu => good ⟨U,hu,hr⟩⟩
        by_cases st : StableEdges cheap X
        · obtain ⟨U,hU,b,out⟩ := can_leave A K X start miss
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          have jc : j≤J := by have h := history X Subset.rfl xs st;have z := wsz X xs;dsimp only [J];omega
          apply ih m (by omega) Y (s+C+D) (j+1) (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) (by omega)
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := fp b;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz zs sz
            have xz : X⊂Z := lt_of_lt_of_le (ssubset_insert out) yz
            have a := history X Subset.rfl xs st
            have z := step_weight cheap X Z xz st sz
            omega
          · have r₁ : B+1-X.card=(B+1-Y.card)+1 := by omega
            have r₂ : J+1-j=(J+1-(j+1))+1 := by omega
            rw [r₁,r₂,Nat.add_mul,Nat.add_mul,one_mul,one_mul] at budget
            omega
        · unfold StableEdges at st
          push Not at st
          obtain ⟨U,hU,b,bc,out⟩ := st
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          apply ih m (by omega) Y (s+C) j (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) jcap
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := cp b bc;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz
            exact history Z ((subset_insert _ _).trans yz)
          · have r₁ : B+1-X.card=(B+1-Y.card)+1 := by omega
            rw [r₁,Nat.add_mul,one_mul] at budget
            omega
  apply solve B {K} 0 1 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) (by omega)
  · intro U hu
    exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hu).symm⟩
  · intro Y inc _ sy
    exact stable_weight cheap Y (singleton_nonempty K |>.mono inc) sy
  · simp [J]


theorem bound (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (C D B : ℕ) (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K R : Edge) (S : Family) (legal : ∀ U∈S,U.card=2) (nS : S.card≤B)
    (outside : ∀ U∈orbitEdges A K,¬U⊆R → U∈S) (hit : ∃ U∈orbitEdges A K,U⊆R) :
    ∃ w : List A,cost p w≤B*C+((B+1)/2)*D ∧ pre A K w⊆R :=
  to_predicate A p cheap C D B cp fp chain K (fun U => U⊆R) S legal nS outside hit

#print axioms to_predicate
#print axioms bound
end ParamEdgeRoute
