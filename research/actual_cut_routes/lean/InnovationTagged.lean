import InnovationJoint
import InnovationOnePrice

/-! Physical reset bound with arbitrarily overlapping surcharges. Every tag
uses one joint error image across all of its letters. A balanced replacement
may drop tags, allowing cheaper options during sign recovery. -/
namespace InnovationTagged
open Finset Module InnovationOrbit InnovationColumns InnovationPhysical
open InnovationMasks (bits free)
variable {I A J Q α : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]

structure Control (f : A → I → I) (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ)) where
  P : A → Module.End ℝ (I → ℝ)
  cheap : ∀ a,¬free on a → P a∈Algebra.adjoin ℝ ((fun u => operator (f u)) '' {u | free on u})
  error : ∀ a j,on j a=true → LinearMap.range (operator (f a)-P a) ≤ D j

def price (a : ℕ) (delta : J → ℕ) (on : J → A → Bool) (g : A) := a+∑ j,bits on g j*delta j

def bound (r a : ℕ) (delta d : J → ℕ) := (r-1)*a+∑ j,min (r-1) (d j)*delta j

omit [Fintype A] in
theorem priced (a : ℕ) (delta : J → ℕ) (on : J → A → Bool) (w : List A) :
    cost (price a delta on) w=w.length*a+∑ j,high (on j) w*delta j := by
  induction w with
  | nil => simp [cost,high]
  | cons x w ih =>
    have expand : (∑ j,high (on j) (x::w)*delta j)=(∑ j,high (on j) w*delta j)+∑ j,bits on x j*delta j := by
      simp only [high,bits,Nat.add_mul,sum_add_distrib]
    simp only [cost,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,expand,List.length_cons,Nat.succ_mul]
    unfold price;omega

theorem fewer {p : A → A → ℝ} {u v : List A} (m : InnovationBalance.Matches p u v)
    (on : J → A → Bool) (allowed : ∀ a z,0<p a z → ∀ j,on j z=true → on j a=true) :
    v.length=u.length ∧ ∀ j,high (on j) v ≤ high (on j) u := by
  induction m with
  | nil => simp [high]
  | @cons a z u v hab tail ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro j
    have old := ih.2 j
    by_cases h : on j z=true
    · have h' := allowed a z hab j h
      simpa [high,h,h'] using old
    · have hz : on j z=false := by simpa using h
      cases hy : on j a <;> simp [high,hz,hy] <;> omega

theorem expand (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ))
    (control : Control f on D) (family : InnovationOnePrice.Family f m)
    (allowed : ∀ a z,0<family.prob a z → ∀ j,on j z=true → on j a=true)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ) (S : Finset I) (ne : S.Nonempty) (proper : S≠univ) :
    ∃ w : List A,mass m S < mass m (pullback (fun i => walk f i w) S) ∧
      cost (price a delta on) w ≤ bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) := by
  classical
  obtain ⟨hn,posWord⟩ := observable f m pos S ne proper sync
  obtain ⟨u,ul,uh,nz⟩ := InnovationJoint.escape (fun i => operator (f i)) control.P on D (LinearMap.ker (measure m))
    control.cheap control.error (centered m S) hn posWord
  rw [LinearMap.mem_ker] at nz
  obtain ⟨w,pattern,up⟩ := InnovationBalance.positive (fun i => operator (f i)) (measure m) family.prob family.nonnegative
    family.positive family.invariant _ (initial m S) _ nz
  obtain ⟨sameLen,less⟩ := fewer pattern on allowed
  rw [measured] at up
  have pop := mass_pos m pos S ne
  have cap := mass_lt m pos S proper
  have total : 0<(mass m univ:ℝ) := by exact_mod_cast (show 0 < mass m univ by omega)
  refine ⟨w,by exact_mod_cast (sub_pos.mp (pos_of_mul_pos_right up total.le)),?_⟩
  rw [priced,sameLen]
  simp only [Module.finrank_fintype_fun_eq_card] at ul uh
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ul) (sum_le_sum (fun j _ => Nat.mul_le_mul_right _ ((less j).trans (uh j))))

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ))
    (control : Control f on D) (family : InnovationOnePrice.Family f m)
    (allowed : ∀ g z,0<family.prob g z → ∀ j,on j z=true → on j g=true)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ)
    (raw : ∀ g,∃ u : List α,u.length ≤ price a delta on g ∧ ∀ i,M.evalFrom (e i) u=e (f g i)) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+(mass m univ-m x)*bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) := by
  apply InnovationPhysical.reset M e v enters m _ x
  intro S ne proper
  obtain ⟨u,inc,cheap⟩ := expand f m pos on D control family allowed sync a delta S ne proper
  obtain ⟨w,wl,act⟩ := realize M e f _ raw u
  exact ⟨_,inc,w,wl.trans cheap,fun i hi => ⟨walk f i u,(mem_filter.mp hi).2,act i⟩⟩

#print axioms expand
#print axioms reset
end InnovationTagged
