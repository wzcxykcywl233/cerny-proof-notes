import InnovationCount
import InnovationBalance
import InnovationPhysical

/-! One expensive price band on a genuine synchronizing core. Every strict
preimage expansion pays only for the common range of the expensive errors.
The physical reset cost counts the initial word and all subsequent returns. -/
namespace InnovationOnePrice
open Finset Module InnovationOrbit InnovationColumns InnovationPhysical
variable {I A Q α : Type*} [Fintype I] [DecidableEq I] [Fintype A]

structure Family (f : A → I → I) (m : I → ℕ) where
  prob : A → A → ℝ
  nonnegative : ∀ a b,0 ≤ prob a b
  positive : ∀ a,0<prob a a
  invariant : ∀ a (x : I → ℝ),(∑ b,prob a b*measure m (operator (f b) x))=measure m x

structure Control (f : A → I → I) (high : A → Bool) (D : Submodule ℝ (I → ℝ)) where
  P : A → Module.End ℝ (I → ℝ)
  cheap : ∀ a,high a=true → P a∈Algebra.adjoin ℝ ((fun u => operator (f u)) '' {u | high u=false})
  error : ∀ a,high a=true → LinearMap.range (operator (f a)-P a) ≤ D

def bound (r d a c : ℕ) := (r-1)*a+min (r-1) d*(c-a)

theorem expand (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (b : A → Bool) (D : Submodule ℝ (I → ℝ))
    (control : Control f b D) (family : Family f m)
    (same : ∀ a z,0<family.prob a z → b a=b z) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z)
    (a c : ℕ) (S : Finset I) (ne : S.Nonempty) (proper : S≠univ) :
    ∃ w : List A,mass m S < mass m (pullback (fun i => walk f i w) S) ∧
      cost (Price a c b) w ≤ bound (Fintype.card I) (finrank ℝ D) a c := by
  classical
  obtain ⟨hn,posWord⟩ := observable f m pos S ne proper sync
  obtain ⟨u,ul,uh,nz⟩ := InnovationCount.escape (fun i => operator (f i)) control.P b D (LinearMap.ker (measure m))
    control.cheap control.error (centered m S) hn posWord
  rw [LinearMap.mem_ker] at nz
  obtain ⟨w,pattern,up⟩ := InnovationBalance.positive (fun i => operator (f i)) (measure m) family.prob family.nonnegative
    family.positive family.invariant _ (initial m S) _ nz
  obtain ⟨sameLen,sameHigh⟩ := InnovationBalance.profile pattern b same
  rw [measured] at up
  have pop := mass_pos m pos S ne
  have cap := mass_lt m pos S proper
  have total : 0<(mass m univ:ℝ) := by exact_mod_cast (show 0 < mass m univ by omega)
  have diff := pos_of_mul_pos_right up total.le
  refine ⟨w,by exact_mod_cast (sub_pos.mp diff),?_⟩
  rw [priced,←sameLen,←sameHigh]
  simp only [Module.finrank_fintype_fun_eq_card] at ul uh
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ul) (Nat.mul_le_mul_right _ uh)

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (b : A → Bool) (D : Submodule ℝ (I → ℝ))
    (control : Control f b D) (family : Family f m) (same : ∀ g z,0<family.prob g z → b g=b z)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a c : ℕ)
    (raw : ∀ g,∃ u : List α,u.length ≤ Price a c b g ∧ ∀ i,M.evalFrom (e i) u=e (f g i)) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+(mass m univ-m x)*bound (Fintype.card I) (finrank ℝ D) a c := by
  apply InnovationPhysical.reset M e v enters m _ x
  intro S ne proper
  obtain ⟨u,inc,cheap⟩ := expand f m pos b D control family same sync a c S ne proper
  obtain ⟨w,wl,act⟩ := realize M e f _ raw u
  exact ⟨_,inc,w,wl.trans cheap,fun i hi => ⟨walk f i u,(mem_filter.mp hi).2,act i⟩⟩

#print axioms expand
#print axioms reset
end InnovationOnePrice
