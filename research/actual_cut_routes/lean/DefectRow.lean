import PoolRows

/-! Domain and image bookkeeping for a rank-one-defect row, including two
consecutive gates separated by a permutation of the surviving labels. -/
namespace DefectRow
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Witness (s : I → I) where
  missed : I
  ker : Finset I
  size : ker.card=2
  same : ∀ i∈ker,∀ j∈ker,s i=s j
  only : ∀ i j,i≠j → s i=s j → i∈ker ∧ j∈ker
  range : univ.image s=univ.erase missed

theorem witness (f : I → I) (rank : (univ.image f).card+1=Fintype.card I)
    (bad : ¬Function.Injective f) : Nonempty (Witness f) := by
  classical
  have coll : ∃ x y : I,x≠y ∧ f x=f y := by by_contra! ok;exact bad (fun x y eq => by by_contra ne;exact (ok x y ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  let R := univ.erase x
  have same : R.image f=univ.image f := by
    apply le_antisymm (image_subset_iff.mpr (fun i _ => mem_image_of_mem f (mem_univ i)))
    intro z hz;obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    by_cases eq : u=x
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq ▸ hit.symm⟩
    · exact mem_image.mpr ⟨u,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩
  have rc : R.card+1=Fintype.card I := by simpa [R] using card_erase_add_one (mem_univ x)
  have one := injOn_of_card_image_eq (show (R.image f).card=R.card by rw [same];omega)
  let E := univ.image f
  have ec : Eᶜ.card=1 := by rw [card_compl];change E.card+1=Fintype.card I at rank;omega
  obtain ⟨m,hm⟩ := card_eq_one.mp ec
  have em : E=univ.erase m := by
    ext z
    have a : z∈Eᶜ ↔ z=m := by rw [hm,mem_singleton]
    simpa using not_congr a
  refine ⟨⟨m,{x,y},card_pair ne,?_,?_,em⟩⟩
  · intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  · intro i j ij eq
    have inR (a b : I) (ax : a≠x) (bx : b≠x) (e : f a=f b) : a=b :=
      one (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨bx,mem_univ _⟩) e
    by_cases ix : i=x
    · subst i;have jy := inR j y ij.symm ne.symm (eq.symm.trans hit);simp [jy]
    by_cases jx : j=x
    · subst j;have iy := inR i y ij ne.symm (eq.trans hit);simp [iy]
    exact (ij (inR i j ix jx eq)).elim

theorem avoid (s g : I → I) (S : Witness s) (G : Witness g) (p : Equiv.Perm I)
    (out : p S.missed∉G.ker) : (univ.image (g ∘ p ∘ s)).card+2≤Fintype.card I := by
  classical
  let U := (univ.image s).image p
  have eq : U=univ.erase (p S.missed) := by
    dsimp [U]
    rw [S.range]
    ext z
    simp only [mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨i,hi,rfl⟩;exact fun h => hi (p.injective h)
    · intro h;exact ⟨p.symm z,fun eq => h (by rw [←eq, p.apply_symm_apply]),p.apply_symm_apply _⟩
  obtain ⟨x,y,ne,ke⟩ := card_eq_two.mp G.size
  have inside : G.ker⊆U := fun i hi => eq ▸ mem_erase.mpr ⟨fun e => out (e ▸ hi),mem_univ _⟩
  have hx : x∈G.ker := by simp [ke]
  have hy : y∈G.ker := by simp [ke]
  have strict : (U.image g).card<U.card := by
    have le : (U.image g).card≤U.card := card_image_le
    by_contra! bigger
    exact ne ((injOn_of_card_image_eq (le_antisymm le bigger)) (inside hx) (inside hy) (G.same x hx y hy))
  have cnt : U.card+1=Fintype.card I := by rw [eq];simpa using card_erase_add_one (mem_univ (p S.missed))
  change (univ.image (g ∘ p ∘ s)).card+2≤Fintype.card I
  have images : U.image g=univ.image (g ∘ p ∘ s) := by simp [U,image_image,Function.comp_def]
  rw [←images];omega

#print axioms witness
#print axioms avoid
end DefectRow
