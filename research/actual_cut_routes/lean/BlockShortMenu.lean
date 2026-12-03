import BlockShellPrice

/-! Shrinking the allowed real-return depth after a block growth. -/
namespace BlockShortMenu
open SaturatedRows BlockOrbitLayers Finset
variable {A I Q E D : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

omit [Fintype Q] [DecidableEq Q] in
theorem component_anti (old : I → E) {a b : ℕ} (le : a≤b) :
    Nat.card (Class M e c old b) ≤ Nat.card (Class M e c old a) := by
  have incl : move M e c old a ≤ move M e c old b := by
    intro x y moveLow
    rcases moveLow with h | ⟨u,m,out⟩
    · exact Or.inl h
    · exact Or.inr ⟨u,m.trans le,out⟩
  let collapse : Class M e c old a → Class M e c old b :=
    Quotient.map id (fun x y eq => Relation.EqvGen.mono incl x y eq)
  apply Nat.card_le_card_of_surjective collapse
  intro y
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
  exact ⟨label M e c old a x,rfl⟩

theorem connected_at (fine : I → D) (old : I → E) (B j h : ℕ)
    (ein : Function.Injective e)
    (refines : ∀ x y, fine x=fine y → old x=old y)
    (together : ∀ u : List A, u.length ≤ B → ∀ x y, fine x=fine y →
      old (ret M e c u x)=old (ret M e c u y))
    (perm : ∀ u : List A, u.length ≤ B → Function.Injective (ret M e c u))
    (connected : ∀ x y, Relation.EqvGen (move M e c old B) x y)
    (big : ∀ x : I, h ≤ Nat.card {y : I // fine y=fine x})
    (budget : Fintype.card Q-Fintype.card I < h*j) :
    ∀ x y, Relation.EqvGen (move M e c old j) x y := by
  classical
  have one : Nat.card (Class M e c old j) ≤ 1 := by
    by_contra! many
    have price := BlockShellPrice.total M e c fine old B h ein refines together perm connected big j
    have packed : j ≤ ∑ i ∈ range j, (Nat.card (Class M e c old (i+1))-1) := by
      calc
        j = ∑ _i ∈ range j, 1 := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have le : i+1 ≤ j := mem_range.mp hi
          have lower := component_anti M e c old le
          omega
    have low := Nat.mul_le_mul_left h packed
    omega
  have small : Subsingleton (Class M e c old j) := Finite.card_le_one_iff_subsingleton.mp one
  intro x y
  exact Quotient.exact (small.elim (label M e c old j x) (label M e c old j y))

#print axioms connected_at
end BlockShortMenu
