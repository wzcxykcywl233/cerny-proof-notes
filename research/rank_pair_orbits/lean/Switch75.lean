import SwitchOrCell
import ClosedPrice
import BallCuts
import PairCost57

/-! In the last five depths the required discount can exceed the
first-move limit. The alternative to pair invariance is cheap too. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 1600000 in
theorem switchPrice75 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : Fintype.card Q≤75) (lo : 18≤v.length)
    (ten : PairIn M 10 (v.length+Fintype.card Q-7-4))
    (miss : ¬PairIn M 10 (v.length+Fintype.card Q-7-(2*v.length-20))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401) := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  let L:=n-10-(2*d-20)
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+Fintype.card Q-7-(2*v.length-20) by omega]
    exact miss
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit 17 k (L-18) L
    (by omega) (by omega) (by omega) (by omega) perm fail with st|two
  · let B : Finset (Fin 11):={x,y}
    have bc : B.card=2:=card_pair ne
    have bp : B≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
    have price:=(SplitWindow.growBall M reach e c ei onto 17 B
      (card_pos.mp (by omega)) bp st).trans (card_le_card (SplitWindow.ballInside M e c 17 st))
    have pen : n+2<11+3*17+(SplitWindow.pool c {x,y}).card := by
      change n+2<11+3*17+(SplitWindow.pool c B).card
      omega
    have via:=fun no => pairCellsOfPrice M reach e c ei onto 17
      (fun u ul => perm u (by omega)) x y ne st no pen
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 4 (by decide) (.inr ten) 17 (by omega) (by omega) (.inr ⟨st,via⟩)
    exact ⟨w,hw,by split <;> omega⟩
  obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 4 (by decide) (.inr ten) k (by omega) (by omega) (.inl two)
  exact ⟨w,hw,by split <;> omega⟩

#print axioms switchPrice75
end LongReturns.Window57
