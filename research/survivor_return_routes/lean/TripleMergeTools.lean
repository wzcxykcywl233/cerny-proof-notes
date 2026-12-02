import RegularSixEdges
import SmallEdgeRoute

/-! Transport of an explicitly counted kernel edge to a collision among
at most three representatives. -/
namespace TripleMergeTools
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix

def Lands {α Q : Type*} (M : DFA α Q) (e : I → Q) (R : Edge) (z : List α) (V : Edge) :=
  ∀ i∈R,∃ j∈V,M.evalFrom (e i) z=e j

theorem glue {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q)
    (R V : Edge) (z u : List α) (lands : Lands M e R z V)
    (two : (V.image (fun i => M.evalFrom (e i) u)).card≤2) :
    (R.image (fun i => M.evalFrom (e i) (z++u))).card≤2 := by
  apply (card_le_card (t:=V.image (fun i => M.evalFrom (e i) u)) _).trans two
  intro q h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,eq⟩ := lands i hi
  exact mem_image.mpr ⟨j,hj,by rw [DFA.evalFrom_of_append,eq]⟩

theorem loses {Q : Type*} [DecidableEq Q] (f : I → Q) (R : Edge) (rc : R.card≤3)
    (x y : I) (hx : x∈R) (hy : y∈R) (ne : x≠y) (eq : f x=f y) : (R.image f).card≤2 := by
  have le := (card_image_le (s:=R) (f:=f))
  by_contra! big
  have same : (R.image f).card=R.card := by omega
  exact ne ((injOn_of_card_image_eq same) hx hy eq)

theorem on_edge {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (x y : I) (ne : x≠y) (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (merge : s x=s y) (R : Edge) (rc : R.card≤3) (w : List A) (raw : List α)
    (act : ∀ i,M.evalFrom (e i) raw=e ((action A).evalFrom i w)) (target : pre A {x,y} w⊆R) :
    (R.image (fun i => M.evalFrom (e i) (raw++h))).card≤2 := by
  obtain ⟨g,hg⟩ := eval_perm A w
  have into (i : I) (good : i∈({x,y}:Edge)) : g.symm i∈R := by
    apply target
    apply (mem_pre _ _ _ _).mpr
    rwa [hg,g.apply_symm_apply]
  apply loses _ R rc (g.symm x) (g.symm y) (into x (by simp)) (into y (by simp)) (fun eq => ne (g.symm.injective eq))
  simp [DFA.evalFrom_of_append,act,hg,gate,merge]

theorem cost_le {A : Type*} (p : A → ℕ) (bound : ∀ b,p b≤9) (w : List A) : cost p w≤9*w.length := by
  induction w with
  | nil => simp
  | cons b w ih => simp [Nat.mul_succ];have := bound b;omega

end TripleMergeTools
