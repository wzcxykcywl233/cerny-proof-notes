import Mathlib

/-! The same neutral word changes only one source difference.  In particular
an initial zero signal cannot remain zero when a test sees that difference.
This statement applies to real columns and therefore to indicator columns of
actual target subsets. -/
namespace DoubleFoldColumn

variable {I : Type*} [DecidableEq I]

def fold (x z y t : I) (i : I) : I := if i=x then y else if i=z then t else i

noncomputable def unit (p : I) : I → ℝ := fun i => if i=p then 1 else 0

theorem change (x z y t : I) (xz : x≠z) (v : I → ℝ)
    (neutral : v y+v t=v x+v z) :
    (v ∘ fold x z y t)-v=(v y-v x) • (unit x-unit z) := by
  funext i
  by_cases ix : i=x
  · subst i
    simp [fold,unit,xz]
  by_cases iz : i=z
  · subst i
    simp [fold,unit,ix]
    linarith
  simp [fold,unit,ix,iz]

theorem breaks_silence (x z y t : I) (xz : x≠z) (v : I → ℝ)
    (neutral : v y+v t=v x+v z) (active : v y≠v x)
    (test : (I → ℝ) →ₗ[ℝ] ℝ)
    (silent : test v=0) (seen : test (unit x-unit z)≠0) :
    test (v ∘ fold x z y t)≠0 := by
  have eq := congrArg test (change x z y t xz v neutral)
  rw [map_sub, map_smul, silent, sub_zero, smul_eq_mul] at eq
  rw [eq]
  exact mul_ne_zero (sub_ne_zero.mpr active) seen

theorem mass_change [Fintype I] (x z y t : I) (xz : x≠z) (v : I → ℝ) :
    (∑ i,v (fold x z y t i))-(∑ i,v i)=v y+v t-v x-v z := by
  classical
  have point (i : I) :
      v (fold x z y t i)-v i=(if i=x then v y-v x else 0)+(if i=z then v t-v z else 0) := by
    by_cases ix : i=x
    · subst i;simp [fold,xz]
    by_cases iz : i=z
    · subst i;simp [fold,ix]
    simp [fold,ix,iz]
  rw [←Finset.sum_sub_distrib]
  simp only [point,Finset.sum_add_distrib]
  simp
  ring

/-- A commuting virtual operator converts an actual averaged root identity
into a balancing identity for a more complicated drift. No such operator
is required among the original letters. -/
theorem push_balance {V J : Type*} [AddCommGroup V] [Module ℝ V] [Fintype J]
    (B : V →ₗ[ℝ] V) (T : J → V →ₗ[ℝ] V) (c : J → ℝ) (root : V)
    (commutes : ∀ j,B (T j root)=T j (B root))
    (balance : ∑ j,c j • T j root=0) : ∑ j,c j • T j (B root)=0 := by
  have lift := congrArg B balance
  simpa only [map_sum,map_smul,map_zero,commutes] using lift

#print axioms change
#print axioms breaks_silence
#print axioms mass_change
#print axioms push_balance
end DoubleFoldColumn
