import PairCost57

/-! Charge the collision pair at the full radius, while pricing the
orbits of its complement at a smaller radius. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem wideCells (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k m : ℕ) (lk : l≤k) (mk : m≤k) (size : Fintype.card Q<11+3*m+k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ) :
    ∃ A C : Finset (Fin 11), Cell M e c m A ∧ Cell M e c m C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ := by
  classical
  let B : Finset (Fin 11):={x,y}
  have bc : B.card=2:=card_pair ne
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sub : ({x} : Finset (Fin 11))⊂B := by
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    intro h
    have b:=card_le_card h
    rw [bc,card_singleton] at b
    omega
  have price : B.card+k+l≤(pool c B).card := by
    by_contra! t
    exact no_split M reach e c ei onto l k lk B {x} (singleton_nonempty _) sub bp st ss t
  apply pairCellsOfPrice M reach e c ei onto m (fun u ul => perm u (ul.trans mk)) x y ne
    (fun u ul => st u (ul.trans mk)) no
  change Fintype.card Q+2<11+3*m+(pool c B).card
  omega

#print axioms wideCells
end LongReturns.Window55
