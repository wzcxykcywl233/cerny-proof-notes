import SaturatedLayers

/-! A first change to the entire m-coordinate physical histogram occurs
within N-m+1 original letters. No injectivity on the initial particles
and no equality among their color multiplicities are required. -/
namespace FrozenRawExit
open SaturatedRows SaturatedLayers Module
variable {A Q I J : Type*} [Fintype I] [Fintype Q] [Fintype J]

theorem short_histogram (M : DFA A Q) (e : I → Q) (c : Q → J)
    (onto : Function.Surjective c)
    (late : ∃ w : List A, tally (ret M e c w) ≠ tally (c ∘ e)) :
    ∃ u : List A, u.length ≤ Fintype.card Q-Fintype.card J+1 ∧
      tally (ret M e c u) ≠ tally (c ∘ e) := by
  classical
  let d := Fintype.card Q-Fintype.card J+1
  by_contra! failed
  have hide : level M e d ≤ (push c).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    change push c (diff M e w) = 0
    rw [projected,sub_eq_zero]
    exact failed w wl
  obtain ⟨w,late⟩ := late
  have strict (i : ℕ) (inside : i<d) : level M e i < level M e (i+1) := by
    apply lt_of_le_of_ne (SaturatedRows.mono M e (Nat.le_succ i))
    intro same
    have zero := hide (SaturatedRows.mono M e inside.le (plateau M e i same w))
    rw [LinearMap.mem_ker,projected,sub_eq_zero] at zero
    exact late zero
  have rises (n : ℕ) (lim : n≤d) : n≤finrank ℚ (level M e n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have before := ih (by omega)
      have grows := Submodule.finrank_lt_finrank_of_lt (strict n (by omega))
      omega
  have bound := Submodule.finrank_mono hide
  rw [ker_size c onto] at bound
  have high := rises d le_rfl
  dsimp [d] at high bound
  omega

#print axioms short_histogram
end FrozenRawExit
