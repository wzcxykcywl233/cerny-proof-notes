import Mathlib

/-! The integer inequality in the two-population circular return estimate.
The entries of the two arrays are the observed true rotated preimages. -/
namespace CircularTwoCounts
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A positive residual in the heavy count must appear in a size-neutral
return. The price is one actually observed return, not a convex combination. -/
theorem neutral (total heavy : I → ℤ) (t b h K D : ℤ)
    (noGain : ∀ i, total i≤t)
    (lost : ∀ i, total i<t → heavy i-b ≤ K*(t-total i))
    (first : ∑ i, (t-total i)=D)
    (second : ∑ i, (heavy i-b)=h*D)
    (positive : 0<(h-K)*D) :
    ∃ i, total i=t ∧ (h-K)*D≤(Fintype.card I : ℤ)*(heavy i-b) := by
  classical
  let g := fun i => (heavy i-b)-K*(t-total i)
  have bill : ∑ i,g i=(h-K)*D := by
    simp only [g,sum_sub_distrib,←mul_sum,first,second]
    ring
  obtain ⟨i,_,great⟩ := exists_max_image univ g univ_nonempty
  have le : ∑ j, g j ≤ ∑ _ : I,g i := sum_le_sum (fun j hj=>great j hj)
  rw [bill,sum_const,card_univ,nsmul_eq_mul] at le
  have npos : (0:ℤ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have gp : 0<g i := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos npos.le bad
    omega
  have eq : total i=t := by
    by_contra! ne
    have hit := lost i (lt_of_le_of_ne (noGain i) ne)
    dsimp [g] at gp
    omega
  refine ⟨i,eq,?_⟩
  simpa [g,eq] using le

/-- Normalize the preceding heavy-count gain to the contraction of the
unscaled deficit k*t-r*b. -/
theorem deficit (N k r t b b' h K D : ℤ) (rpos : 0≤r)
    (Ndef : N=h*r+k) (Ddef : D=k*t-r*b)
    (gain : (h-K)*D≤N*(b'-b)) :
    N*(k*t-r*b')≤(k+r*K)*D := by
  have less := mul_le_mul_of_nonneg_left gain rpos
  calc
    N*(k*t-r*b') = N*D-r*(N*(b'-b)) := by rw [Ddef];ring
    _ ≤ N*D-r*((h-K)*D) := by omega
    _ = (k+r*K)*D := by rw [Ndef];ring

#print axioms neutral
#print axioms deficit
end CircularTwoCounts
