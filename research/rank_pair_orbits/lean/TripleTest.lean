import CollapseEdge

/-! In a four-point price argument a common blocked endpoint
excludes a hard triple. A colliding pair either meets every hard
triple exactly once or is absent from every hard triple. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar affine)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem commonFour {M : DFA α Q} {e : I→Q} {D : ℕ} (p4 : PairIn M 4 D)
    (g : Fin 3→I) (z : I) (spoke : ∀ i,Blocked M e D (g i) z) :
    ¬∀ i j,i≠j → Blocked M e D (g i) (g j) := by
  intro hard
  let b : Fin 4 → I := Fin.cons z g
  have block (i j : Fin 4) (ne : i≠j) : Blocked M e D (b i) (b j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => simpa [b] using (spoke j).rev
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [b] using spoke i
      | succ j => simpa [b] using hard i j (fun h => ne (congrArg Fin.succ h))
  have inj : Function.Injective (fun i => e (b i)) := by
    intro i j eq
    by_contra ne
    exact block i j ne (by change e (b i)=e (b j) at eq; rw [eq]; exact Cheap.refl _ _ _)
  obtain ⟨i,j,ne,h⟩:=p4 _ inj
  exact block i j ne h

omit [Fintype Q] [DecidableEq Q] in
theorem noTriple {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    {D E : ℕ} (p4 : PairIn M 4 D) (cost : D+v.length+1≤E)
    (g : Fin 3→I) (z : I)
    (spoke : ∀ i,Blocked M e D (ret M e c v (g i)) z) :
    ¬∀ i j,i≠j → Blocked M e E (g i) (g j) := by
  intro hard
  apply commonFour p4 (fun i => ret M e c v (g i)) z spoke
  intro i j ne h
  exact hard i j ne (pushReturn entry v cost h)

omit [DecidableEq Q] in
theorem tripleCount (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (E : ℕ) (B : Finset I) (pos : B.Nonempty)
    (cheap : Clique M e E B)
    (test : (∀ g : Fin 3→I,(∀ i j,i≠j → Blocked M e E (g i) (g j)) → ∃ i,g i∈B) ∨
      (∀ g : Fin 3→I,(∀ i j,i≠j → Blocked M e E (g i) (g j)) → ∀ i,g i∉B)) :
    PairIn M 3 (E+Fintype.card Q) := by
  obtain ⟨x,hx⟩:=pos
  rcases test with some | none
  · let f (i : I) : ℚ := if i∈B then 2 else -1
    apply affine M hs reach a e c onto entry E 3 (by decide) f ⟨x,by simp [f,hx]⟩
    intro g hard
    obtain ⟨j,hj⟩:=some g hard
    have eq (i : Fin 3) : g i∈B ↔ i=j := by
      refine ⟨fun hu => ?_,fun h => h.symm ▸ hj⟩
      by_contra ne
      exact hard i j ne (cheap _ hu _ hj)
    have form (i : Fin 3) : f (g i) = (if i=j then (3:ℚ) else 0)-1 := by
      unfold f
      simp only [eq]
      split <;> norm_num
    simp [form,sum_sub_distrib]
  · let f (i : I) : ℚ := if i∈B then 1 else 0
    apply affine M hs reach a e c onto entry E 3 (by decide) f ⟨x,by simp [f,hx]⟩
    intro g hard
    exact sum_eq_zero (fun i _ => if_neg (none g hard i))

#print axioms commonFour
#print axioms noTriple
#print axioms tripleCount
end LongReturns.Window57
