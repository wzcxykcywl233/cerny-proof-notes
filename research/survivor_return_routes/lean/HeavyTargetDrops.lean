import Mathlib.Tactic

/-! If all light atoms have unit mass and heavy mass exceeds the number
of light atoms, strict mass growth pays for actual cardinality decreases. -/
namespace HeavyTargetDrops

def size (x : ℕ × ℕ) : ℕ := x.1 + x.2
def wt (M : ℕ) (x : ℕ × ℕ) : ℕ := x.1*M+x.2

def falls (x : ℕ × ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | y::ys => (if size y < size x then 1 else 0) + falls y ys

theorem count (M m k : ℕ) (heavy : m<M) (x : ℕ × ℕ) (xs : List (ℕ × ℕ))
    (bound : ∀ a ∈ x::xs, a.1≤k ∧ a.2≤m)
    (rises : (x::xs).Pairwise (fun a b => wt M a < wt M b)) : falls x xs ≤ k-x.1 := by
  induction xs generalizing x with
  | nil => simp [falls]
  | cons y ys ih =>
    have xb := bound x (by simp)
    have yb := bound y (by simp)
    have pair := List.pairwise_cons.mp rises
    have gain := pair.1 y (by simp)
    have tail := ih y (fun a ha => bound a (List.mem_cons_of_mem x ha)) pair.2
    have le : x.1 ≤ y.1 := by
      by_contra! less
      have price := Nat.mul_le_mul_right M (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at price
      dsimp [wt] at gain
      omega
    simp only [falls]
    split_ifs with down
    · have strict : x.1 < y.1 := by
        by_contra! rev
        have eq := Nat.le_antisymm le rev
        dsimp [wt] at gain
        dsimp [size] at down
        rw [eq] at gain down
        omega
      omega
    · omega

#print axioms count
end HeavyTargetDrops
