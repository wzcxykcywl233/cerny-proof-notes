import TwoTail
import PrimeOdd
import LabelRoute
import Thirds

/-! A uniform last-pair price on seven labels, allowing two cheap orbits. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth ChromaticFive
variable {α Q : Type} [Fintype Q]

def lastFee (n S K L : ℕ) := max (18*L+3*S+1) (n-1+S+5*K+11*L)

theorem tail (M : DFA α Q) (a : α) (e : Fin 7→Q) (c : Q→Fin 7)
    (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v))
    (kd : k<v.length) (ge : 7≤Fintype.card Q) :
    PairIn M 2 (lastFee (Fintype.card Q) (v.length+1) (k+1) (l+1)) := by
  classical
  intro f _
  refine ⟨0,1,by decide,?_⟩
  let s:=ret M e c v
  have gate (i : Fin 7) : M.evalFrom (e i) (v++[a])=e (s i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  by_cases short : Trans M e c l
  · obtain ⟨w,wl,eq⟩:=PrimeGate.pair M e (action M e c l) fee (l+1) (v.length+1) (by omega)
      (fun g => Nat.add_le_add_right g.property 1) (fun g => perm g.val (g.property.trans lk))
      short (realize M a e c entry l) _ (by simp) s gate bad (c (f 0)) (c (f 1))
    refine ⟨a::w,by unfold lastFee; simp only [List.length_cons];omega,?_⟩
    change M.evalFrom (M.step (f 0) a) w=M.evalFrom (M.step (f 1) a) w
    rwa [entry,entry]
  · obtain ⟨U,pos,neg,stable⟩ := partition M e c l k short
    have coll : ∃ x y : Fin 7,x≠y ∧ s x=s y := by
      by_contra! avoid
      exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
    obtain ⟨x,y,xy,hit⟩:=coll
    have ed : Cheap M (v.length+1) (e x) (e y) :=
      ⟨v++[a],by simp,by rw [gate,gate,hit]⟩
    obtain ⟨w,wl,h⟩:=twoTail M a e c entry (by decide) k perm all U pos neg l lk stable chain
      _ x y xy ed (f 0) (f 1)
    have ub : U.card*Uᶜ.card-1≤11 := by
      have cc:=U.card_le_univ
      rw [card_compl,Fintype.card_fin]
      rw [Fintype.card_fin] at cc
      interval_cases hU : U.card <;> decide
    have := Nat.mul_le_mul_right (l+1) ub
    simp only [Fintype.card_fin] at wl
    exact ⟨w,by unfold lastFee;omega,h⟩

#print axioms tail
end LongReturns.OrbitWindow
