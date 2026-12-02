import TenCrossBudget
import TenRawAxes

/-! Infer the two complementary orbits and their physical pool surplus from
a cut separation and strong connectivity, respectively. -/
namespace TenOrbitEntry
open Finset MulAction TenMoves TenCrossBudget

/-- A pair separated by every nontrivial orbit cut forces exactly two orbits
whenever the first orbit is proper. -/
theorem split_orbits (H : Subgroup (Equiv.Perm I)) (x y : I)
    (proper : orbit H x ≠ Set.univ)
    (split : ∀ j : I, orbit H j ≠ Set.univ → (x∈orbit H j) ≠ (y∈orbit H j)) :
    (orbit H x)ᶜ=orbit H y := by
  have allproper (j : I) : orbit H j ≠ Set.univ := by
    intro h
    have hx : x∈orbit H j := h ▸ Set.mem_univ _
    exact proper ((orbit_eq_iff.mpr hx).trans h)
  have distinct : y∉orbit H x := fun hy =>
    split x proper (propext ⟨fun _ => hy,fun _ => mem_orbit_self _⟩)
  ext j
  change (j∉orbit H x) ↔ j∈orbit H y
  constructor
  · intro h
    have h' : x∉orbit H j := fun hx => h (orbit_eq_iff.mp (orbit_eq_iff.mpr hx).symm)
    by_contra no
    have no' : y∉orbit H j := fun yy => no (orbit_eq_iff.mp (orbit_eq_iff.mpr yy).symm)
    exact split j (allproper j) (propext ⟨fun hx => (h' hx).elim,fun hy => (no' hy).elim⟩)
  · intro h hy
    exact distinct (orbit_eq_iff.mp ((orbit_eq_iff.mpr h).symm.trans (orbit_eq_iff.mpr hy)))

/-- A nonempty representative set and all its one-step images lie in its
physical pool. Strong connectivity forces a physical state beyond the
representatives in that pool. -/
theorem pool_extra {α : Type*} (M : DFA α Point)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (c : I → I) (e : I → Point) (inj : Function.Injective e)
    (X : Finset I) (ne : X.Nonempty)
    (initial : ∀ i∈X, extend c (e i) ∈ X)
    (one : ∀ a i, i∈X → extend c (M.step (e i) a) ∈ X) :
    hasExtra c X := by
  classical
  let B := X.image e
  let P := univ.filter (fun q : Point => extend c q∈X)
  have sub : B ⊆ P := by
    intro q h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,initial i hi⟩
  have cb : B.card=X.card := card_image_of_injective _ inj
  change X.card<P.card
  by_contra! bad
  have eq : B=P := eq_of_subset_of_card_le sub (by omega)
  have closed (q) (hq : q∈B) (a : α) : M.step q a∈B := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,one a i hi⟩
  have stay (w : List α) (q : Point) (hq : q∈B) : M.evalFrom q w ∈ B := by
    induction w generalizing q with
    | nil => exact hq
    | cons a w ih => exact ih _ (closed q hq a)
  obtain ⟨i,hi⟩ := ne
  have all : B=univ := by
    apply eq_univ_of_forall; intro q
    obtain ⟨w,hw⟩ := reach (e i) q
    exact hw ▸ stay w (e i) (mem_image_of_mem _ hi)
  rw [all] at cb
  have small : X.card≤5 := by simpa using X.card_le_univ
  simp at cb; omega

#print axioms split_orbits
#print axioms pool_extra
end TenOrbitEntry
