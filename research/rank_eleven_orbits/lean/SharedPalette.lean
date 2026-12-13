import BadDeletes

/-! A palette for one extra vertex. Every obstructing g-set uses all
g colours. An unused vertex may take the colour of the second possible deletion. -/
namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

set_option maxHeartbeats 1000000 in
theorem sharedPalette (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (g : ℕ) (lo : 5≤g) (size : U.card≤g+1)
    (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z) :
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j := by
  classical
  by_cases someBad : ∃ X : Finset I,X⊆U ∧ X.card≤g ∧ ¬Bicolour R X
  swap
  · exact ⟨fun _ => ⟨0,by omega⟩,fun Z sub sz h => (someBad ⟨Z,sub,sz,h⟩).elim⟩
  obtain ⟨X,sub,xc,fail⟩:=someBad
  have eq : X.card=g:=le_antisymm xc (by by_contra! h; exact fail (small X h))
  let idx : X ≃ Fin g:=Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])
  have deletion (Z : Finset I) (sz : Z.card=g) (s : Z⊆U) (i : I) (hi : i∈U) (miss : i∉Z) :
      U.card=g+1 ∧ U.erase i=Z := by
    have sube : Z⊆U.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => miss (e ▸ hj),s hj⟩
    have h:=card_le_card sube
    rw [card_erase_of_mem hi] at h
    exact ⟨by omega,(eq_of_subset_of_card_le sube (by rw [card_erase_of_mem hi];omega)).symm⟩
  have target : ∃ x : X,∀ y : X,¬Bicolour R (U.erase y.val) → U.card=g+1 → y=x := by
    by_cases alt : ∃ x : X,¬Bicolour R (U.erase x.val) ∧ U.card=g+1
    · obtain ⟨x,bad,uc⟩:=alt
      obtain ⟨z,hz,zx⟩ : ∃ z∈U,z∉X := by
        by_contra! incl
        have :=card_le_card (show U⊆X from fun z hz => incl z hz)
        omega
      have out : ¬Bicolour R (U.erase z) := by rwa [(deletion X eq sub z hz zx).2]
      refine ⟨x,?_⟩
      intro y b _
      by_contra ne
      exact notThree R sym U g lo uc (fun V _ => small V) z x.val y.val hz (sub x.property)
        (sub y.property) (fun e => zx (e.symm ▸ x.property)) (fun e => zx (e.symm ▸ y.property))
        (fun e => ne (Subtype.ext e.symm)) out bad b
    · exact ⟨idx.symm ⟨0,by omega⟩,fun y b h => (alt ⟨y,b,h⟩).elim⟩
  obtain ⟨x,hx⟩:=target
  let key (a : I) := if h : a∈X then idx ⟨a,h⟩ else idx x
  refine ⟨key,?_⟩
  intro Z s sz b j
  have zc : Z.card=g:=le_antisymm sz (by by_contra! h;exact b (small Z h))
  let y:=idx.symm j
  by_cases keep : y.val∈Z
  · exact ⟨y.val,keep,by simp [key,y.property,y]⟩
  obtain ⟨uc,del⟩:=deletion Z zc s _ (sub y.property) keep
  have same:=hx y (by rwa [del]) uc
  obtain ⟨z,hz,zx⟩ : ∃ z∈U,z∉X := by
    by_contra! incl
    have :=card_le_card (show U⊆X from fun z hz => incl z hz)
    omega
  have dz : z≠y.val:=fun e => zx (e.symm ▸ y.property)
  refine ⟨z,by rw [←del];exact mem_erase.mpr ⟨dz,hz⟩,?_⟩
  simp [key,zx,←same,y]

#print axioms sharedPalette
end LongReturns.TightOdd
