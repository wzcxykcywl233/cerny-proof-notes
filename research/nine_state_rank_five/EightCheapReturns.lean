import FivePointReturns
import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! An eight-state rank-five entry with a transitive family of two-step
permutation words. The singular return is supplied by the fiber collision lemma. -/
namespace EightCheapReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem reset {α Q : Type*} [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : Fintype.card Q = 8) (a : α) (e : Fin 5 → Q) (c : Q → Fin 5)
    (onto : Function.Surjective c) (entry : ∀ q, M.step q a = e (c q))
    (A : Equiv.Perm (Fin 5) → Prop) (cross : FiveFamilyCover.Crosses A)
    (raw : ∀ p, A p → ∃ t : List α, t.length ≤ 2 ∧ ∀ i, M.evalFrom (e i) t = e (p i)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 45 := by
  obtain ⟨v,hv,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  simp only [Fintype.card_fin, hn] at hv
  let s (i : Fin 5) := c (M.evalFrom (e i) v)
  have hz (i : Fin 5) : M.evalFrom (e i) (v ++ [a]) = e (s i) := by
    simpa [DFA.evalFrom_of_append, s] using entry (M.evalFrom (e i) v)
  obtain ⟨t,x,h,hl⟩ := FiveFamilyCover.transitive_five_returns M e A cross 2 raw (v ++ [a]) s hz bad
  refine ⟨[a] ++ t, ⟨x,fun q => ?_⟩, ?_⟩
  · rw [DFA.evalFrom_of_append]
    change M.evalFrom (M.step q a) t = x
    rw [entry]
    exact h _
  · simp only [List.length_append, List.length_singleton] at hl ⊢
    omega

#print axioms reset
end EightCheapReturns
