import AnchorFlow
import AnchorPacketTable
/-! Balanced signed transfer matrices give a finite graph certificate
for all target cuts, without enumerating subsets of the core. -/
namespace AnchorGraphTable
open Finset AnchorPackets AnchorPacketTable AnchorFlow SaturatedRaw
open scoped Classical
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
variable {Z : K → Type*} [∀k,Fintype (Z k)]

theorem certify (n : K → I → ℕ) (mix : K → ℚ) (f : ∀k,Z k → I → I) (p : ∀k,Z k → I) (ν : ∀k,Z k → ℚ)
    (F : K → I → I → ℚ) (observed : ∀k,F k=kernel (drift n mix) (f k) (p k) (ν k))
    (balanced : ∀k i,∑j : I,F k j i=∑j : I,F k i j)
    (nonnegative : ∀k i j,i≠j → 0≤F k i j+F k j i)
    (connected : ∀k,∀i∈support (n k),∀j∈support (n k),
      Relation.ReflTransGen (fun x y => 0<F k x y+F k y x) i j) :
    AnchorPacketRaw.positiveCuts n mix f p ν:=by
  intro k B non sub proper
  rw [←markedCut,←observed k]
  apply practical _ _ (balanced k)
  · intro x hx y hy
    exact nonnegative k x y (fun e => (mem_compl.mp hx) (e ▸ hy))
  · obtain ⟨a,ha⟩:=non
    obtain ⟨b,hs,hb⟩:=not_subset.mp (show ¬support (n k)⊆B from fun eq => proper (Subset.antisymm sub eq))
    have path:=connected k b hs a (sub ha)
    by_contra! no
    have closed (x y : I) (out : x∉B) (edge : 0<F k x y+F k y x) : y∉B:=by
      intro inside;exact (not_lt_of_ge (no x (mem_compl.mpr out) y inside)) edge
    have walk (j : I) (h : Relation.ReflTransGen (fun x y => 0<F k x y+F k y x) b j) : j∉B:=by
      induction h with
      | refl => exact hb
      | tail _ edge ih => exact closed _ _ ih edge
    exact walk a path ha

#print axioms certify
end AnchorGraphTable
