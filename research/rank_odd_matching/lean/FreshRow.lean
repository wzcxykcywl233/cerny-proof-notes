import Thirds

/-! Before all states are reached, some coordinate first appears at each depth. -/
namespace LongReturns.Row56
open Finset
variable {α Q I : Type}

theorem fresh (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (U : Finset I) (pos : U.Nonempty) (i : ℕ)
    (out : ∃ q,∀ x∈U,∀ w : List α,w.length< i → M.evalFrom (e x) w≠q) :
    ∃ x∈U,∃ w : List α,w.length≤ i ∧
      ∀ y∈U,∀ v : List α,v.length< i → M.evalFrom (e y) v≠M.evalFrom (e x) w := by
  obtain ⟨x,hx⟩:=pos
  obtain ⟨q,nq⟩:=out
  by_contra! bad
  have all (w : List α) : ∃ y∈U,∃ v : List α,v.length< i ∧ M.evalFrom (e y) v=M.evalFrom (e x) w := by
    induction w using List.reverseRecOn with
    | nil => exact bad x hx [] (by simp)
    | append_singleton w a ih =>
      obtain ⟨y,hy,v,vl,eq⟩:=ih
      obtain ⟨z,hz,u,ul,ue⟩:=bad y hy (v++[a]) (by simp;omega)
      rw [DFA.evalFrom_of_append,eq,←DFA.evalFrom_of_append] at ue
      exact ⟨z,hz,u,ul,ue⟩
  obtain ⟨w,hw⟩:=reach (e x) q
  obtain ⟨y,hy,v,vl,eq⟩:=all w
  exact nq y hy v vl (eq.trans hw)

#print axioms fresh
end LongReturns.Row56
