import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Card

/-! Finite coordinate tests for a cloud in a rational vector space. -/
namespace ChooseProbes
open Set Finset Module
variable {I V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem choose (c : I → V →ₗ[ℚ] ℚ)
    (sep : ∀ x y : V, (∀ i, c i x = c i y) → x = y) :
    ∃ s : Finset I, s.card ≤ finrank ℚ V ∧
      ∀ x y : V, (∀ i ∈ s, c i x = c i y) → x = y := by
  classical
  let H := Submodule.span ℚ (Set.range c)
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range c)
  choose index hindex using hf
  let s : Finset I := Finset.univ.image index
  refine ⟨s, ?_, ?_⟩
  · calc
      s.card ≤ Fintype.card (Fin (finrank ℚ H)) := by
        simpa [s, H] using Finset.card_image_le (s := Finset.univ) (f := index)
      _ = finrank ℚ H := Fintype.card_fin _
      _ ≤ finrank ℚ (Module.Dual ℚ V) := Submodule.finrank_le H
      _ = _ := Subspace.dual_finrank_eq
  · intro x y agree
    let equalizer : Submodule ℚ (Module.Dual ℚ V) :=
      { carrier := {g | g x = g y}
        zero_mem' := rfl
        add_mem' := by intro a b ha hb; change a x + b x = a y + b y; rw [ha, hb]
        smul_mem' := by intro k a ha; change k • a x = k • a y; rw [ha] }
    have hin : Submodule.span ℚ (Set.range f) ≤ equalizer := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change f j x = f j y
      rw [← hindex j]
      exact agree (index j) (by simp [s])
    rw [hspan] at hin
    exact sep x y fun i => hin (Submodule.subset_span (Set.mem_range_self i))

theorem binary (c : I → V →ₗ[ℚ] ℚ)
    (sep : ∀ x y : V, (∀ i, c i x = c i y) → x = y)
    (T : Finset V) (a b : I → ℚ)
    (two : ∀ x ∈ T, ∀ i, c i x = a i ∨ c i x = b i) :
    T.card ≤ 2 ^ finrank ℚ V := by
  classical
  obtain ⟨s, count, injective⟩ := choose c sep
  let code : T → (s → Bool) := fun x i => decide (c i.1 x.1 = a i.1)
  have one : Function.Injective code := by
    intro x y same
    apply Subtype.ext
    apply injective
    intro i hi
    have eqb := congrFun same (⟨i,hi⟩ : s)
    change decide (c i x.1 = a i) = decide (c i y.1 = a i) at eqb
    by_cases h : c i x.1 = a i
    · have hy : c i y.1 = a i := by simpa [h] using eqb.symm
      exact h.trans hy.symm
    · have hy : c i y.1 ≠ a i := by simpa [h] using eqb.symm
      exact ((two _ x.2 i).resolve_left h).trans ((two _ y.2 i).resolve_left hy).symm
  calc
    T.card = Fintype.card T := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (s → Bool) := Fintype.card_le_of_injective code one
    _ = 2 ^ s.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) count

theorem ternary (c : I → V →ₗ[ℚ] ℚ)
    (sep : ∀ x y : V, (∀ i, c i x = c i y) → x = y)
    (T : Finset V)
    (three : ∀ x ∈ T, ∀ i, c i x = -1 ∨ c i x = 0 ∨ c i x = 1) :
    T.card ≤ 3 ^ finrank ℚ V := by
  classical
  obtain ⟨s, count, injective⟩ := choose c sep
  let label (a : ℚ) : Fin 3 := if a = -1 then 0 else if a = 0 then 1 else 2
  have decode (u v : ℚ) (hu : u = -1 ∨ u = 0 ∨ u = 1)
      (hv : v = -1 ∨ v = 0 ∨ v = 1) (h : label u = label v) : u = v := by
    rcases hu with h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 <;>
      subst u <;> subst v <;> norm_num [label] at *
    all_goals
      have bad := congrArg Fin.val h
      norm_num at bad
  let code : T → (s → Fin 3) := fun x i => label (c i.1 x.1)
  have one : Function.Injective code := by
    intro x y same
    apply Subtype.ext
    apply injective
    intro i hi
    exact decode _ _ (three _ x.2 i) (three _ y.2 i) (congrFun same (⟨i,hi⟩ : s))
  calc
    T.card = Fintype.card T := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (s → Fin 3) := Fintype.card_le_of_injective code one
    _ = 3 ^ s.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) count

theorem ternary_nonzero (c : I → V →ₗ[ℚ] ℚ)
    (sep : ∀ x y : V, (∀ i, c i x = c i y) → x = y)
    (T : Finset V) (nz : 0 ∉ T)
    (three : ∀ x ∈ T, ∀ i, c i x = -1 ∨ c i x = 0 ∨ c i x = 1) :
    T.card + 1 ≤ 3 ^ finrank ℚ V := by
  classical
  have bound := ternary c sep (insert 0 T) (by
    intro x hx i
    rcases Finset.mem_insert.mp hx with rfl | h
    · simp
    · exact three _ h _)
  simpa [Finset.card_insert_of_notMem nz] using bound

#print axioms ternary_nonzero
#print axioms choose
#print axioms binary
end ChooseProbes
