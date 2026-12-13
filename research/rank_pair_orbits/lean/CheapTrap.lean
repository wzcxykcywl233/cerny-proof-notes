import OneHole
import LastPrices

/-! A failed ten-point price gives a discount on the final pair or the
last triple. The surviving small side lies in the actual collision pair. -/
namespace LongReturns.Window55
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow SplitEleven Row56
open SplitWindow (inc trapped)
variable {α Q : Type} [Fintype Q]

set_option maxHeartbeats 1300000 in
theorem cheapTrap (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (k L : ℕ) (budget : 2*k+1≤L)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (chain : Two M e c k k) (fail : ¬PairIn M 10 (L+v.length+3))
    (B : ℕ) (big : v.length+1≤B) (four : PairIn M 4 B) :
    PairIn M 2 (B+17*(k+1)+Fintype.card Q) ∨ PairIn M 3 (B+Fintype.card Q) := by
  classical
  have lo : 3≤Fintype.card I:=by decide
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,xy⟩:=bad
  let F:Finset I:={x,y}
  have fc : F.card=2:=card_pair xy
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  obtain ⟨z,hz,eq⟩ : ∃ z∈F,X=univ.erase z := by
    rcases omits xy _ hit X xc inj with h|h
    · exact ⟨x,mem_insert_self _ _,h⟩
    exact ⟨y,by simp [F],h⟩
  let D:=action M e c k
  have miss (f : I→I) (fi : Function.Injective f)
      (ok : Set.InjOn (ret M e c v) ((X.image f) : Set I)) : f z∈F := by
    rw [eq,image_erase fi,image_univ_of_surjective (Finite.surjective_of_injective fi)] at ok
    by_contra no
    have ax : x≠f z := fun h => no (h ▸ mem_insert_self _ _)
    have ay : y≠f z := fun h => no (h ▸ (by simp [F]))
    exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)
  have stuck (w : List (Letter α k)) (wl : w.length≤2) : D.evalFrom z w∈F := by
    rcases w with _|⟨u,_|⟨t,_|⟨b,w⟩⟩⟩
    · exact hz
    · exact miss _ (perm u.val u.property) (avoid u.val (u.property.trans (by omega))).2
    · have comp : ret M e c (u.val++[a]++t.val)=(ret M e c t.val) ∘ (ret M e c u.val) := by
        funext i
        have step : M.evalFrom (e i) (u.val++[a])=e (ret M e c u.val i) := by
          rw [DFA.evalFrom_of_append]
          exact entry _
        change c (M.evalFrom (e i) ((u.val++[a])++t.val))=c (M.evalFrom (e (ret M e c u.val i)) t.val)
        rw [DFA.evalFrom_of_append,step]
      exact miss _ ((perm t.val t.property).comp (perm u.val u.property))
        (by rw [←comp];exact (avoid _ (by have := u.property;have := t.property;simp;omega)).2)
    · simp at wl
  obtain ⟨U,un,uf,closed⟩:=trapped D F fc z stuck
  have cl : Clique M e B U := by
    have gate (i : I) (hi : i∈U) : M.evalFrom (e i) (v++[a])=e (ret M e c v x) := by
      rw [DFA.evalFrom_of_append]
      have eq : ret M e c v i=ret M e c v x := by
        rcases mem_insert.mp (uf hi) with rfl|h
        · rfl
        rw [mem_singleton.mp h,hit]
      rw [←eq]
      exact entry _
    exact fun i hi j hj => ⟨v++[a],by simpa using big,(gate i hi).trans (gate j hj).symm⟩
  by_cases across : Cross M e B U
  · left
    have small : U.card≤2 := (card_le_card uf).trans fc.le
    have neg : Uᶜ.Nonempty := by
      rw [←card_pos,card_compl,Fintype.card_fin]
      omega
    have full:=fill M a e c entry k perm chain U un neg (fun i hi b _ => closed _ hi b) _ across
    have ub : U.card*Uᶜ.card-1≤17 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    refine pairSign M hs reach a e c onto entry _ U un U Subset.rfl
      (fun i hi j hj => inc (cl i hi j hj) (by omega)) ?_ ?_
    · simp [Clique]
    exact fun i hi j hj => inc (full i hi j hj) (Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) B)
  exact Or.inr (threeCost M hs reach a e c ei onto entry B four U un cl across)
#print axioms cheapTrap
end LongReturns.Window55
