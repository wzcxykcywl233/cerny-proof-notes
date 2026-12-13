import ThreeCells

/-! A transitive nine-point complement leaves either two orbits or a
pointwise fixed pair. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type}

theorem oneCell (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (st : Invar M e c k {x,y})
    (cell : Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    Two M e c k k ∨ ∀ u : List α,u.length≤k → ret M e c u x=x := by
  by_cases fx : ∀ u : List α,u.length≤k → ret M e c u x=x
  · exact .inr fx
  push Not at fx
  obtain ⟨u,ul,move⟩:=fx
  have right : ret M e c u x=y:=by
    have h:=(st u ul x).mpr (mem_insert_self _ _)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
  have left : ret M e c u y=x:=by
    have h:=(st u ul y).mpr (by simp)
    exact (mem_insert.mp h).resolve_right (fun t => ne (perm _ ul (right.trans (mem_singleton.mp t).symm)))
  let B : Finset (Fin 11):={x,y}
  let D:=action M e c k
  have path (i j : Fin 11) (same : i∈B ↔ j∈B) :
      ∃ w : List (Letter α k),D.evalFrom i w=j := by
    by_cases h : i∈B
    · have t:=same.mp h
      simp only [B,mem_insert,mem_singleton] at h t
      rcases h with rfl|rfl <;> rcases t with rfl|rfl
      · exact ⟨[],rfl⟩
      · exact ⟨[⟨u,ul⟩],right⟩
      · exact ⟨[⟨u,ul⟩],left⟩
      · exact ⟨[],rfl⟩
    exact cell.2.2.2 i (mem_compl.mpr h) j (mem_compl.mpr (fun t => h (same.mpr t)))
  have closed (U : Finset (Fin 11)) (s : WeightedBallGrowth.Stable D (fun g => g.val.length≤k) U)
      (i j : Fin 11) (hi : i∈U) (hj : j∉U) : ¬(i∈B ↔ j∈B) := by
    intro eq
    obtain ⟨w,rfl⟩:=path i j eq
    apply hj
    clear hj eq
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact s _ ih g g.property
  left
  intro X Y xn sub yp sx sy
  obtain ⟨i,hi⟩:=xn
  obtain ⟨j,hj,nj⟩:=not_subset.mp sub.2
  obtain ⟨t,nt⟩ : ∃ t,t∉Y:=by by_contra! h;exact yp (eq_univ_of_forall h)
  have a:=closed X sx i j hi nj
  have b:=closed Y sy i t (sub.1 hi) nt
  have z:=closed Y sy j t hj nt
  tauto

#print axioms oneCell
end LongReturns.Window55
