import SplitLabels

/-! A set in one of two closed orbits cannot be common to all short translates
of a smaller configuration. The price is the number of extra slots plus one. -/
namespace LongReturns.SplitWindow
open Finset

theorem avoidBy {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : X.card<Uᶜ.card)
    (m : ℕ) (diff : X.card<D.card+m) :
    ∃ w : List γ,w.length≤ m ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) := by
  classical
  by_contra! all
  let Y (j : ℕ) := univ.filter (fun i => ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D)
  have mem (j : ℕ) (i : I) : i∈Y j ↔ ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D := by
    simp [Y]
  have inside (j : ℕ) : D⊆Y j := fun i hi => (mem _ _).mpr ⟨[],by simp,hi⟩
  have cover (j : ℕ) (hj : j≤ m) : Y j⊆X := by
    intro i hi
    obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all w (wl.trans hj) hit)
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A perm w
    change A.evalFrom x w=A.evalFrom i w at eq
    rw [hp,hp] at eq
    exact p.injective eq ▸ hx
  have stay (w : List γ) (i : I) (hi : i∈U) : A.evalFrom i w∈U := by
    induction w generalizing i with
    | nil => exact hi
    | cons b w ih => exact ih _ (st _ hi b)
  obtain ⟨u,hu⟩ := pos
  obtain ⟨d,hd⟩ := start
  have step (j : ℕ) (hj : j< m) : Y j⊂Y (j+1) := by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
      exact (mem _ _).mpr ⟨w,by omega,hit⟩
    intro back
    have keep : Closed A (Y j)ᶜ := by
      intro i hi b
      apply mem_compl.mpr
      intro h
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp h
      exact mem_compl.mp hi (back ((mem _ _).mpr ⟨b::w,by simp;omega,hit⟩))
    have yes : u∈(Y j)ᶜ := by
      apply mem_compl.mpr
      intro contra
      obtain ⟨w,_,hit⟩ := (mem _ _).mp contra
      exact mem_compl.mp (sub hit) (stay w u hu)
    have proper : (Y j)ᶜ≠univ := by
      intro eq
      exact mem_compl.mp (show d∈(Y j)ᶜ from eq ▸ mem_univ d) (inside j hd)
    rcases only _ ⟨u,yes⟩ proper keep with eq|eq
    · have eq' : Y j=Uᶜ := by rw [←eq,compl_compl]
      exact (not_le.mpr room) (eq' ▸ card_le_card (cover j hj.le))
    · rw [eq] at yes
      exact mem_compl.mp yes hu
  have grow (j : ℕ) (hj : j≤ m) : D.card+j≤(Y j).card := by
    induction j with
    | zero => simpa only [Nat.add_zero] using card_le_card (inside 0)
    | succ j ih =>
      have small := ih (by omega)
      have large := card_lt_card (step j (by omega))
      omega
  exact (not_le.mpr diff) ((grow m le_rfl).trans (card_le_card (cover m le_rfl)))

theorem avoidCore {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : X.card<Uᶜ.card)
    (diff : X.card<D.card+4) :
    ∃ w : List γ,w.length≤4 ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) :=
  avoidBy A perm U pos st only D X sub start room 4 diff

#print axioms avoidBy
#print axioms avoidCore
end LongReturns.SplitWindow
