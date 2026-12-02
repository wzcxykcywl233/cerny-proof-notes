import PoolRows

/-! Compose rank-dependent physical rows on one chosen route. A rank skipped
by a gate is charged zero. -/
namespace RouteIteration
open Finset PoolRows

def bank (price : ℕ → ℕ) (n : ℕ) := ∑ j∈range n,if j=0 then 0 else price (j+1)

theorem mono (p : ℕ → ℕ) {i j : ℕ} (ij : i≤j) : bank p i≤bank p j :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr ij) (by intros;omega)

theorem run {α Q I : Type*} [DecidableEq I] (M : DFA α Q) (e : I → Q)
    (good : Finset I → Prop) (price : ℕ → ℕ)
    (step : ∀ X,good X → 2≤X.card → ∃ f : I → I,Row M e f (price X.card) ∧
      (X.image f).card<X.card ∧ good (X.image f)) (X : Finset I) (hx : good X) :
    ∃ f : I → I,Row M e f (bank price X.card) ∧ (X.image f).card≤1 := by
  classical
  have loop (n : ℕ) : ∀ T : Finset I,T.card=n → good T →
      ∃ f : I → I,Row M e f (bank price n) ∧ (T.image f).card≤1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T tc tg
      by_cases low : n≤1
      · exact ⟨id,⟨[],by simp,fun _ => rfl⟩,by simpa [tc] using low⟩
      obtain ⟨f,raw,sm,keep⟩ := step T tg (by omega)
      obtain ⟨g,done,one⟩ := ih (T.image f).card (by omega) (T.image f) rfl keep
      obtain ⟨w,wl,act⟩ := comp raw done
      have sz := mono price (show (T.image f).card≤n-1 by omega)
      have eq : bank price n=bank price (n-1)+price n := by
        rcases n with _|m
        · omega
        · have ne : m≠0 := by omega
          simp [bank,sum_range_succ,ne]
      exact ⟨g ∘ f,⟨w,by rw [tc] at wl;rw [eq];omega,act⟩,by simpa [image_image] using one⟩
  exact loop X.card X rfl hx

#print axioms run
end RouteIteration
