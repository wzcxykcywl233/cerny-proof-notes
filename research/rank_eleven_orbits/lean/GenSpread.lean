import Middle
import SplitLabels

/-! Propagate one hard edge by positive return words. The cost to cover
one endpoint only uses that endpoint's orbit. To cover both, use coprimality
and the size of the Cartesian product of the two orbits. -/
namespace LongReturns.OrbitFee
open Finset OrbitWindow SaturatedRows ChromaticFive
open SplitWindow (inc)
variable {α Q I : Type}

def Hard (M : DFA α Q) (e : I→Q) (B : ℕ) (i j : I) := ¬Cheap M B (e i) (e j)
def Cell (M : DFA α Q) (e : I→Q) (c : Q→I) (l : ℕ) (U : Finset I) :=
  U.Nonempty ∧ SplitWindow.Invar M e c l U ∧
  ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j

theorem cellStep {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (g : Letter α l) :
    (action M e c l).step x g∈V :=
  (cv.2.1 g.val g.property x).mpr hx

theorem cellWord {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (w : List (Letter α l)) :
    (action M e c l).evalFrom x w∈V := by
  induction w using List.reverseRecOn with
  | nil => exact hx
  | append_singleton w g ih =>
    rw [DFA.evalFrom_of_append]
    exact cellStep cv _ ih g

theorem pushHard {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l N R T : ℕ}
    (cost : R+N*(l+1)≤T) {w : List (Letter α l)} (len : w.length≤N)
    {i j : I} (h : Hard M e T i j) :
    Hard M e R ((action M e c l).evalFrom i w) ((action M e c l).evalFrom j w) :=
  fun cheap => h (inc (pullEdge M a e c entry l w R i j cheap)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (l+1) len) R).trans cost))

theorem spread {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (cu : Cell M e c l U) (cv : Cell M e c l V)
    (cost : R+(U.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Hard M e T x y) :
    ∀ i∈U, ∃ j∈V, Hard M e R i j := by
  classical
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2 x hx i hi
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D x (U.erase i)
    ⟨v,by change (action M e c l).evalFrom x v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have hit : (action M e c l).evalFrom x w=i := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,cellWord cu x hx w⟩)
  have hh:=pushHard entry cost wl h
  rw [hit] at hh
  exact ⟨_,cellWord cv y hy w,hh⟩

theorem complete [Fintype I] {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (cop : Nat.Coprime U.card V.card)
    (cost : R+(U.card*V.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Hard M e T x y) :
    ∀ i∈U, ∀ j∈V, Hard M e R i j := by
  intro i hi j hj
  obtain ⟨w,wl,wx,wy⟩:=productOrbit (action M e c l) U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2 cv.2.2 x hx y hy i hi j hj
  have p:=pushHard entry cost wl h
  rw [wx,wy] at p
  exact p

#print axioms spread
#print axioms complete
end LongReturns.OrbitFee
