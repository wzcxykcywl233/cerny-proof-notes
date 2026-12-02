import TenMoves
import TenOrbitWords

/-! Compute the physical mass of the cross-orbit rectangle and charge a short
word to each of its representative edges. -/
namespace TenCrossBudget
open Finset MulAction TenMoves

def crossSet (X : Finset I) : Finset (I × I) :=
  univ.filter (fun p => p.1<p.2 ∧ ((p.1 ∈ X) ≠ (p.2 ∈ X)))

def massOK (c : I → I) (X : Finset I) : Prop :=
  3*(X.card*(5-X.card)-1)+11 ≤ (∑ i, (CernyFiberLift.fiber (extend c) i).card.choose 2) +
      ∑ p∈crossSet X, (CernyFiberLift.fiber (extend c) p.1).card *
                       (CernyFiberLift.fiber (extend c) p.2).card

def hasExtra (c : I → I) (X : Finset I) : Prop :=
  X.card < (univ.filter (fun q : Point => extend c q ∈ X)).card

private theorem budgetD : ∀ X : Finset I, hasExtra doubles X → hasExtra doubles Xᶜ → massOK doubles X := by
  unfold massOK hasExtra
  decide
private theorem budgetU : ∀ X : Finset I, hasExtra uneven X → hasExtra uneven Xᶜ → massOK uneven X := by
  unfold massOK hasExtra
  decide

theorem budget (c : I → I) (shape : c=doubles ∨ c=uneven) (X : Finset I)
    (left : hasExtra c X) (right : hasExtra c Xᶜ) : massOK c X := by
  rcases shape with rfl|rfl
  · exact budgetD X left right
  · exact budgetU X left right


theorem rectangle_finish {α : Type*} (M : DFA α Point) (hs : M.IsSynchronizing)
    (u : List α) (ul : u.length≤5) (ur : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (f : α) (c : I → I) (shape : c=doubles ∨ c=uneven)
    (e : I → Point) (entry : ∀ q, M.step q f=e (extend c q))
    (A : Set (Equiv.Perm I)) (raw : ∀ a : A, ∃ w : List α, w.length≤3 ∧ ∀ i, M.evalFrom (e i) w=e (a.val i))
    (x y : I) (t : List α) (tl : t.length≤4) (hit : M.evalFrom (e x) t=M.evalFrom (e y) t)
    (X : Finset I) (leftOrbit : (↑X : Set I)=orbit (Subgroup.closure A) x)
    (rightOrbit : (↑(Xᶜ) : Set I)=orbit (Subgroup.closure A) y)
    (left : hasExtra c X) (right : hasExtra c Xᶜ) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  have fc (Z : Finset I) : Nat.card (↑Z : Set I)=Z.card := by simp
  have nx : Nat.card (orbit (Subgroup.closure A) x)=X.card := by rw [← leftOrbit]; simp
  have ny : Nat.card (orbit (Subgroup.closure A) y)=5-X.card := by
    rw [← rightOrbit, fc, card_compl]; rfl
  have hx : 0 < X.card := card_pos.mpr ⟨x, show x ∈ (↑X : Set I) by rw [leftOrbit]; exact mem_orbit_self _⟩
  have hy : 0 < Nat.card (orbit (Subgroup.closure A) y) := by
    have : Nonempty (orbit (Subgroup.closure A) y) := ⟨⟨_,mem_orbit_self _⟩⟩
    exact Nat.card_pos
  have cop : (Nat.card (orbit (Subgroup.closure A) x)).Coprime (Nat.card (orbit (Subgroup.closure A) y)) := by
    rw [nx,ny]; rw [ny] at hy
    generalize h : X.card=k at hx hy ⊢
    have hh : k ≤ 4 := by omega
    interval_cases k <;> decide
  have mass := budget c shape X left right
  apply CernyFiberLift.ten_from_fiber_sum M hs (by decide) u ul ur f (extend c) e entry
    (crossSet X) (fun p h => (mem_filter.mp h).2.1) (3*(X.card*(5-X.card)-1)+4)
  · intro p hp
    have diff := (mem_filter.mp hp).2.2
    have go (i j : I) (hi : i∈X) (hj : j∈Xᶜ) := CernyOrbitWords.cross_words M e A raw x y t tl hit cop
      i (leftOrbit ▸ hi) j (rightOrbit ▸ hj)
    by_cases h : p.1 ∈ X
    · have h' : p.2 ∉ X := fun hh => diff (propext ⟨fun _ => hh, fun _ => h⟩)
      obtain ⟨w,hw,wl⟩ := go p.1 p.2 h (mem_compl.mpr h')
      exact ⟨w,by simpa only [nx,ny] using wl,hw⟩
    · have h' : p.2 ∈ X := by
        by_contra hh; exact diff (propext ⟨fun h1 => (h h1).elim, fun h2 => (hh h2).elim⟩)
      obtain ⟨w,hw,wl⟩ := go p.2 p.1 h' (mem_compl.mpr h)
      exact ⟨w,by simpa only [nx,ny] using wl,hw.symm⟩
  · exact mass

#print axioms rectangle_finish

end TenCrossBudget
