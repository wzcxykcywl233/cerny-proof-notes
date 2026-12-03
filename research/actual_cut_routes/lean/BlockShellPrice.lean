import BlockOrbitLayers

/-! Sum of the packet charges in the actual physical state set. -/
namespace BlockShellPrice
open SaturatedRows PhysicalOrbitLayers BlockOrbitLayers Finset
variable {A I Q E D : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

theorem total (fine : I → D) (old : I → E) (B h : ℕ)
    (ein : Function.Injective e)
    (refines : ∀ x y, fine x=fine y → old x=old y)
    (together : ∀ u : List A, u.length ≤ B → ∀ x y, fine x=fine y →
      old (ret M e c u x)=old (ret M e c u y))
    (perm : ∀ u : List A, u.length ≤ B → Function.Injective (ret M e c u))
    (connected : ∀ x y, Relation.EqvGen (move M e c old B) x y)
    (big : ∀ x : I, h ≤ Nat.card {y : I // fine y=fine x}) (L : ℕ) :
    Fintype.card I + h*(∑ j ∈ range L, (Nat.card (Class M e c old (j+1)) - 1)) ≤ Fintype.card Q := by
  classical
  let g := fun j => Nat.card (Class M e c old (j+1))
  have each (j : ℕ) : h*(g j-1) ≤ (shell M e j).card := by
    by_cases many : 1<g j
    · exact (Nat.mul_le_mul_left h (Nat.sub_le _ _)).trans
        (BlockOrbitLayers.charge M e c fine old B j h refines together perm connected big many)
    · have low : g j-1=0 := by omega
      simp [low]
  have base : near M e 0=core e := by
    ext q; rw [near_iff]
    constructor
    · rintro ⟨i,w,len,rfl⟩
      have emp : w=[] := List.length_eq_zero_iff.mp (by omega)
      subst w; exact mem_image_of_mem e (mem_univ i)
    · intro mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact ⟨i,[],by simp,rfl⟩
  have bound (k : ℕ) : Fintype.card I + h*(∑ j ∈ range k,(g j-1)) ≤ (near M e k).card := by
    induction k with
    | zero => simp [base,core,card_image_of_injective _ ein]
    | succ k ih =>
      have sub : near M e k ⊆ near M e (k+1) := DepthPools.mono _ _ (Nat.le_succ _)
      have n := card_le_card sub
      have diff : (shell M e k).card = (near M e (k+1)).card-(near M e k).card :=
        card_sdiff_of_subset sub
      have ck := each k
      rw [sum_range_succ,Nat.mul_add]
      omega
  exact (bound L).trans (card_le_univ _)

#print axioms total
end BlockShellPrice
