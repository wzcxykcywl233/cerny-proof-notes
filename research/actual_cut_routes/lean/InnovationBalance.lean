import InnovationOrbit

/-! Replace each occurrence by another member of its original balanced
family. A nonzero observation has a positive realization of the same
family profile and hence of the same physical price. -/
namespace InnovationBalance
open Finset InnovationOrbit
variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [Fintype A]

def Matches (p : A → A → ℝ) (u v : List A) : Prop := List.Forall₂ (fun a b => 0<p a b) u v

theorem self (p : A → A → ℝ) (pos : ∀ a,0<p a a) (u : List A) : Matches p u u := by
  induction u with
  | nil => exact .nil
  | cons a u ih => exact .cons (pos a) ih

theorem profile {p : A → A → ℝ} {u v : List A} (m : Matches p u v) (tag : A → Bool)
    (same : ∀ a b,0<p a b → tag a=tag b) : u.length=v.length ∧ high tag u=high tag v := by
  induction m with
  | nil => simp [high]
  | @cons a b u v hab tail ih => simp [high,ih.1,ih.2,same a b hab]

theorem positive (T : A → Module.End ℝ V) (μ : V → ℝ) (p : A → A → ℝ)
    (nonnegative : ∀ a b,0 ≤ p a b) (diag : ∀ a,0<p a a)
    (balanced : ∀ a x,(∑ b,p a b*μ (T b x))=μ x)
    (h : V) (zero : μ h=0) (w : List A) (observed : μ (orbit T h w)≠0) :
    ∃ v : List A,Matches p w v ∧ 0<μ (orbit T h v) := by
  classical
  by_contra! none
  have neg : μ (orbit T h w)<0 := lt_of_le_of_ne (none w (self p diag w)) observed
  have strict (u : List A) (all : ∀ v : List A,Matches p u v → μ (orbit T h v) ≤ 0)
      (some : μ (orbit T h u)<0) : μ h<0 := by
    induction u with
    | nil => exact some
    | cons a u ih =>
      have factors (v : List A) (mv : Matches p u v) (b : A) : p a b*μ (T b (orbit T h v)) ≤ 0 := by
        by_cases live : 0<p a b
        · exact mul_nonpos_of_nonneg_of_nonpos (nonnegative a b) (all (b::v) (.cons live mv))
        · have pz : p a b=0 := by have nn := nonnegative a b;linarith
          simp [pz]
      have suffix (v : List A) (hv : Matches p u v) : μ (orbit T h v) ≤ 0 := by
        rw [←balanced a];exact sum_nonpos (fun b _ => factors v hv b)
      have lower : μ (orbit T h u)<0 := by
        rw [←balanced a]
        apply sum_neg' (fun b _ => factors u (self p diag u) b)
        exact ⟨a,mem_univ _,mul_neg_of_pos_of_neg (diag a) some⟩
      exact ih suffix lower
  exact (not_lt_of_ge (le_of_eq zero.symm)) (strict w none neg)

#print axioms positive
end InnovationBalance
