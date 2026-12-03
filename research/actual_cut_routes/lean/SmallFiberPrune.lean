import SuffixTarget

/-! One cheap actual deviation of a balanced equal-fiber partition leaves
a terminal below the least possible nonempty permanent mass. The same
terminal can be removed without repeating the entire minimum-rank word. -/
namespace SmallFiberPrune
open Finset SuffixTarget CoarsePaid
variable {Q A : Type*} [DecidableEq Q]
variable (M : DFA A Q) (R : Finset Q)

def ShrinksBelow (h L : ℕ) : Prop :=
  ∀ T : Finset Q, T⊆R → T.Nonempty → T.card<h →
    ∃ g : List A, Within M (↑R) g ∧ g.length≤L ∧ (pre M R g T).card<T.card

theorem clear (h L : ℕ) (shrink : ShrinksBelow M R h L) (w : List A) (J : Finset Q)
    (small : (pre M R w J).card<h) :
    ∃ u : List A, Within M (↑R) u ∧ u.length≤(pre M R w J).card*L ∧
      pre M R (u++w) J=∅ := by
  classical
  by_cases empty : pre M R w J=∅
  · exact ⟨[],fun _ ha=>ha,by simp,by simpa using empty⟩
  · have pos := nonempty_iff_ne_empty.mpr empty
    obtain ⟨g,closed,cost,less⟩ := shrink (pre M R w J) (filter_subset _ _) pos small
    have next : (pre M R (g++w) J).card < (pre M R w J).card := by
      rw [pre_append M R closed]
      exact less
    obtain ⟨u,uc,up,done⟩ := clear h L shrink (g++w) J (next.trans small)
    have bound := Nat.mul_le_mul_right L (show (pre M R (g++w) J).card+1 ≤ (pre M R w J).card by omega)
    simp only [Nat.add_mul,one_mul] at bound
    exact ⟨u++g,within_append uc closed,by rw [List.length_append]; omega,by simpa [List.append_assoc] using done⟩
termination_by (pre M R w J).card

theorem drop (h L : ℕ) (shrink : ShrinksBelow M R h L) (w : List A) (j : Q)
    (small : (pre M R w {j}).card<h) (present : j∈R.image (fun x => M.evalFrom x w)) :
    ∃ u : List A, Within M (↑R) u ∧ u.length ≤ (h-1)*L ∧
      (R.image (fun x=>M.evalFrom x (u++w))).card < (R.image (fun x=>M.evalFrom x w)).card := by
  classical
  obtain ⟨u,closed,cost,empty⟩ := clear M R h L shrink w {j} small
  refine ⟨u,closed,cost.trans (Nat.mul_le_mul_right _ (by omega)),card_lt_card ?_⟩
  apply lt_iff_le_not_ge.mpr
  constructor
  · intro y hy
    obtain ⟨x,xr,rfl⟩ := mem_image.mp hy
    rw [DFA.evalFrom_of_append]
    exact mem_image_of_mem _ (closed x xr)
  · intro back
    obtain ⟨x,xr,hit⟩ := mem_image.mp (back present)
    have bad : x∈pre M R (u++w) {j} := (mem_pre M R).mpr ⟨xr,mem_singleton.mpr hit⟩
    simpa [empty] using bad

#print axioms clear
#print axioms drop
end SmallFiberPrune
