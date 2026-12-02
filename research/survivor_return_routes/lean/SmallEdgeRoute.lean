import EdgeOrbitSix

/-! Count only the orbit edges outside the destination; this also applies
when the full orbit lies inside a small bipartite graph. -/
namespace SmallEdgeRoute
open Finset SixReturnMotion EdgeOrbitSix

theorem by_count (A : Set Perm) (K T : Edge) (S : Family)
    (outside : ∀ U∈orbitEdges A K,¬U⊆T → U∈S)
    (hit : ∃ U∈orbitEdges A K,U⊆T) :
    ∃ w : List A,w.length≤S.card ∧ pre A K w⊆T := by
  classical
  have search (m : ℕ) : ∀ (X : Family) (j : ℕ),S.card+1-X.card≤ m → K∈X → X⊆orbitEdges A K →
      (∀ U∈X, ∃ w : List A,w.length≤j ∧ pre A K w=U) →
      j+(S.card+1-X.card)≤S.card → ∃ w : List A,w.length≤S.card ∧ pre A K w⊆T := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X j fuel start inside paid budget
      by_cases hh : ∃ U∈X,U⊆T
      · obtain ⟨U,hU,ut⟩ := hh
        obtain ⟨w,wl,eq⟩ := paid U hU
        exact ⟨w,by omega,eq ▸ ut⟩
      have sub : X⊆S := fun U hU => outside _ (inside hU) (fun ut => hh ⟨U,hU,ut⟩)
      have cardX := card_le_card sub
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨V,hV,vt⟩ := hit
        obtain ⟨U,hU,b,out⟩ := can_leave A K X start ⟨V,hV,fun h => hh ⟨V,h,vt⟩⟩
        let Y := insert (back b U) X
        have yc : Y.card=X.card+1 := card_insert_of_notMem out
        apply ih m (by omega) Y (j+1) (by omega) (mem_insert_of_mem start)
          (insert_subset (back_mem _ _ _ _ (inside hU)) inside) _ (by omega)
        intro W hW
        rcases mem_insert.mp hW with rfl|old
        · obtain ⟨w,wl,eq⟩ := paid U hU
          exact ⟨b::w,by simp;omega,by rw [pre_cons,eq]⟩
        · obtain ⟨w,wl,eq⟩ := paid W old
          exact ⟨w,by omega,eq⟩
  apply search S.card {K} 0 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) _ (by simp)
  intro U hU
  exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hU).symm⟩

def cross (T : Edge) : Family := T.biUnion (fun x => Tᶜ.image (fun y => {x,y}))

theorem cross_bound (T : Edge) (tc : T.card=3) : (cross T).card≤9 := by
  have sum := card_biUnion_le (s:=T) (t:=fun x => Tᶜ.image (fun y => ({x,y}:Edge)))
  have up := sum_le_sum (s:=T) (fun x _ => (card_image_le : (Tᶜ.image (fun y => ({x,y}:Edge))).card≤Tᶜ.card))
  have c : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  change (cross T).card≤_ at sum
  simp [tc,c] at up
  omega

theorem in_cross (T : Edge) {x y : I} (hx : x∈T) (hy : y∉T) : ({x,y}:Edge)∈cross T :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_compl.mpr hy,rfl⟩⟩

theorem cross_seven (T V : Edge) (tc : T.card=3) (vc : V.card=3) (v1 : V≠T) (v2 : V≠Tᶜ) :
    (cross T \ V.powersetCard 2).card≤7 := by
  classical
  have comp : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  have intersection (S : Edge) (sc : S.card=3) (ns : V≠Sᶜ) : (V∩S).Nonempty := by
    by_contra! empty
    have co : V⊆Sᶜ := by
      intro x hx;apply mem_compl.mpr
      intro hs;have hh : x∈V∩S := mem_inter.mpr ⟨hx,hs⟩
      simp [empty] at hh
    exact ns (eq_of_subset_of_card_le co (by rw [card_compl,vc,sc,Fintype.card_fin]))
  obtain ⟨x,hx⟩ := intersection T tc v2
  obtain ⟨y,hy⟩ := intersection Tᶜ comp (by simpa using v1)
  obtain ⟨vx,xt⟩ := mem_inter.mp hx
  obtain ⟨vy,yc⟩ := mem_inter.mp hy
  have yt := mem_compl.mp yc
  have xy : x≠y := fun eq => yt (eq ▸ xt)
  obtain ⟨z,vz,zx,zy⟩ : ∃ z∈V,z≠x ∧ z≠y := by
    by_contra! h
    have sub : V⊆{x,y} := by
      intro t ht;simp only [mem_insert,mem_singleton]
      by_cases e : t=x
      · exact Or.inl e
      · exact Or.inr (h t ht e)
    have up := card_le_card sub
    rw [card_pair xy] at up;omega
  let Y := V.powersetCard 2 ∩ cross T
  have av : ({x,y}:Edge)∈Y := mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vx,vy],card_pair xy⟩,in_cross T xt yt⟩
  have force (U : Edge) (hu : U∈Y) (zU : z∈U) : 2≤Y.card := by
    have ne : U≠{x,y} := by intro e;simpa [e,zx,zy] using zU
    have h := card_le_card (show ({U,{x,y}}:Family)⊆Y by simp [insert_subset_iff,hu,av])
    rwa [card_pair ne] at h
  have lower : 2≤Y.card := by
    by_cases iz : z∈T
    · apply force {z,y} _ (by simp)
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vz,vy],card_pair zy⟩,in_cross T iz yt⟩
    · apply force {x,z} _ (by simp)
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vx,vz],card_pair zx.symm⟩,in_cross T xt iz⟩
  have up := cross_bound T tc
  rw [card_sdiff]
  change 2≤(V.powersetCard 2 ∩ cross T).card at lower
  omega

#print axioms by_count
#print axioms cross_seven
end SmallEdgeRoute
