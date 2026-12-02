import EdgeOrbitSix

/-! Reaching a kernel edge from a three-point configuration uses at most six
expensive expansions among at most twelve expansions of the inverse edge ball. -/
namespace WeightedEdgeRoute
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix

def FixedEdge {A : Set Perm} (cheap : A → Prop) (U : Edge) := ∀ b,cheap b → back b U=U
noncomputable def weight {A : Set Perm} (cheap : A → Prop) (X : Family) : ℕ := by
  classical
  exact X.card+(X.filter (FixedEdge cheap)).card

theorem stable_weight {A : Set Perm} (cheap : A → Prop) (X : Family)
    (nz : X.Nonempty) (inv : StableEdges cheap X) : 2≤weight cheap X := by
  classical
  have pos := card_pos.mpr nz
  by_cases two : 2≤X.card
  · unfold weight;omega
  obtain ⟨U,eq⟩ := card_eq_one.mp (show X.card=1 by omega)
  have fix : FixedEdge cheap U := by
    intro b bc
    simpa [eq] using inv U (eq ▸ mem_singleton_self _) b bc
  have h : ({U} : Family).filter (FixedEdge cheap)={U} := by ext V;simp; rintro rfl;exact fix
  rw [weight,eq,h];simp

theorem step_weight {A : Set Perm} (cheap : A → Prop) (X Y : Family) (inc : X⊂Y)
    (sx : StableEdges cheap X) (sy : StableEdges cheap Y) : weight cheap X+2≤weight cheap Y := by
  classical
  let Z := Y\X
  have ne : Z.Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inc.le).mp inc))
  have st : StableEdges cheap Z := by
    intro U h b bc
    exact mem_sdiff.mpr ⟨sy U (mem_sdiff.mp h).1 b bc,fun t => (mem_sdiff.mp h).2 ((reflect cheap X sx b bc U).mp t)⟩
  have dz := stable_weight cheap Z ne st
  have incf := filter_subset_filter (FixedEdge cheap) inc.le
  have cardZ : Z.card=Y.card-X.card := card_sdiff_of_subset inc.le
  have eq : (Z.filter (FixedEdge cheap))=(Y.filter (FixedEdge cheap))\(X.filter (FixedEdge cheap)) := by
    ext U;simp [Z];tauto
  unfold weight at dz ⊢
  rw [eq,card_sdiff_of_subset incf,cardZ] at dz
  have a := card_le_card inc.le
  have b := card_le_card incf
  omega

theorem bound (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (cp : ∀ a,cheap a → p a≤7) (fp : ∀ a,p a≤9)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K R : Edge) (kc : K.card=2) (triple : R.card=3)
    (hit : ∃ U∈orbitEdges A K,U⊆R) :
    ∃ w : List A,cost p w≤96 ∧ pre A K w⊆R := by
  classical
  let E := orbitEdges A K
  let S := (univ : Edge).powersetCard 2 \ R.powersetCard 2
  have sub2 : R.powersetCard 2 ⊆ (univ : Edge).powersetCard 2 := by
    intro U h;exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have nS : S.card=12 := by
    dsimp [S];rw [card_sdiff_of_subset sub2,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin,triple];decide
  have wsz (X : Family) (xs : X⊆S) : weight cheap X≤13 := by
    have one : (X.filter (FixedEdge cheap)).card≤1 := by
      apply card_le_one.mpr
      intro U hu V hv
      have edgeCard (Z) (hZ : Z∈X) : Z.card=2 := (mem_powersetCard.mp (mem_sdiff.mp (xs hZ)).1).2
      exact fixed_unique cheap chain U V (edgeCard _ (mem_filter.mp hu).1) (edgeCard _ (mem_filter.mp hv).1)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hh := card_le_card xs
    unfold weight;omega
  have solve (m : ℕ) : ∀ (X : Family) (s j : ℕ),13-X.card≤ m → K∈X → X⊆E → j≤7 →
      (∀ U∈X,∃ w : List A,cost p w≤ s ∧ pre A K w=U) →
      (∀ Y : Family,X⊆Y → Y⊆S → StableEdges cheap Y → 2*j≤weight cheap Y) →
      s+7*(13-X.card)+2*(7-j)≤96 → ∃ w : List A,cost p w≤96 ∧ pre A K w⊆R := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X s j fuel start inside jcap paid history budget
      by_cases good : ∃ U∈X,U⊆R
      · obtain ⟨U,hU,hr⟩ := good
        obtain ⟨w,hl,eq⟩ := paid _ hU
        exact ⟨w,by omega,eq ▸ hr⟩
      have xs : X⊆S := by
        intro U hu
        have size := (EdgeOrbitSix.size _ _ U (inside hu)).trans kc
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,
          fun h => good ⟨U,hu,(mem_powersetCard.mp h).1⟩⟩
      have maxX : X.card≤12 := (card_le_card xs).trans nS.le
      cases m with
      | zero => omega
      | succ m =>
        have miss : ∃ U∈orbitEdges A K,U∉X := by
          obtain ⟨U,he,hr⟩ := hit; exact ⟨U,he,fun hu => good ⟨U,hu,hr⟩⟩
        by_cases st : StableEdges cheap X
        · obtain ⟨U,hU,b,out⟩ := can_leave A K X start miss
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          have jc : j≤6 := by have h := history X Subset.rfl xs st;have z := wsz X xs;omega
          apply ih m (by omega) Y (s+9) (j+1) (by omega) (mem_insert_of_mem start)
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
          · omega
        · unfold StableEdges at st
          push Not at st
          obtain ⟨U,hU,b,bc,out⟩ := st
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          apply ih m (by omega) Y (s+7) j (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) jcap
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := cp b bc;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz
            exact history Z ((subset_insert _ _).trans yz)
          · omega
  apply solve 12 {K} 0 1 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) (by decide)
  · intro U hu
    exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hu).symm⟩
  · intro Y inc _ sy
    exact stable_weight cheap Y (singleton_nonempty K |>.mono inc) sy
  · simp

#print axioms bound
end WeightedEdgeRoute
