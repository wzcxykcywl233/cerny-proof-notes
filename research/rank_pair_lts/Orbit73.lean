import Reduce73

/-! Repeatedly increase the radius of invariance of the colliding pair.
With a swap use risePairAt. Without a swap use the extra ball of a
fixed point to buy tests from both missing labels. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem iterate73 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (eq : Fintype.card Q=73) (lo : 17≤v.length) (hi : v.length≤19)
    (multi : ¬Two M e c (v.length-1) (v.length-1))
    (small : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (hard : ∀ C, PairIn M 10 C → 1407<14*v.length+19*C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
  let d:=v.length
  let k:=d-1
  let L:=if d=17 then 41 else if d=18 then 39 else 38
  let m:=if d=19 then 10 else 9
  have rows : (d=17 ∧ L=41 ∧ m=9) ∨ (d=18 ∧ L=39 ∧ m=9) ∨ (d=19 ∧ L=38 ∧ m=10) := by
    unfold L m
    have lower : 17≤d := lo
    have upper : d≤19 := hi
    interval_cases d <;> decide
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    intro p
    have := hard _ p
    omega
  by_contra slow
  have ten : PairIn M 10 (v.length+Fintype.card Q-7-6) := by
    by_contra miss
    apply slow
    have init:=start M hs _ 10 (by decide) (by omega) small
    apply pay M hs a size reach e c ei onto entry v depth bad earlier small 5184 0 6
      (if d=19 then 12 else 15) (d-8) 0 _ _ miss
    · split <;> exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    apply relax init
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  let B:Finset (Fin 11):={x,y}
  let Via (s : ℕ):= ¬Cell M e c s Bᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c s A ∧ Cell M e c s C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=Bᶜ
  have noVia (s : ℕ) (lb : 9≤ s) (ub : s≤16) (st : Invar M e c s B) : ¬Via s := by
    intro via
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 6 (by decide) (.inr ten) s (by omega) (by omega) (.inr ⟨st,via⟩)
    exact slow ⟨w,hw,by omega⟩
  have increase (s j : ℕ) (lb : 9≤ s) (ub : s≤11) (sj : s≤ j) (jk : j≤16)
      (fee : 63-4*s+j+1≤L) (st : Invar M e c s B) : Invar M e c j B := by
    rcases Row56.risePairAt M a e c entry (by decide) v x y ne hit s j k L sj
      (by omega) (by omega) perm st (by rw [Fintype.card_fin];exact fail) with fx|up
    case inr => exact up
    have no:=noVia s lb (by omega) st
    have out : ¬Cell M e c s Bᶜ := fun yes => no (fun neg => (neg yes).elim)
    rcases pairOrAll M reach e c ei onto s s (63-4*s) le_rfl (by omega) (by omega)
        (fun u ul => perm u (by omega)) x y ne fx st out with parts|all
    · exact (no (fun _ => parts)).elim
    obtain ⟨_,pres⟩:=allPres M a e c entry v x y ne hit (63-4*s) j L fee all fail
    apply OrbitWindow.reflect M e c j j le_rfl (fun u ul => perm u (by omega))
    intro z hz g gl
    let u:=g.val
    have ul : u.length≤ j:=gl
    have ui:=perm u (by omega)
    obtain ⟨y',hy,im⟩:=pres u ul z hz
    rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at im
    have he : ret M e c u z=y' := by
      by_contra neq
      have p : ret M e c u z∈univ.erase y':=mem_erase.mpr ⟨neq,mem_univ _⟩
      rw [←im] at p
      exact notMem_erase _ _ p
    exact show ret M e c u z∈B from he.symm ▸ hy
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    (by omega) (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact multi two.2
  have more:=increase m 11 (by omega) (by omega) (by omega) (by decide) (by omega) st
  have rise:=increase 11 16 (by decide) le_rfl (by decide) le_rfl (by omega) more
  have bc : B.card=2:=card_pair ne
  have bp : B≠univ:=by intro he;rw [he,card_univ,Fintype.card_fin] at bc;omega
  have price:=(SplitWindow.growBall M reach e c ei onto 16 B
    (card_pos.mp (by omega)) bp rise).trans (card_le_card (SplitWindow.ballInside M e c 16 rise))
  have pen : Fintype.card Q+2<11+3*16+(SplitWindow.pool c {x,y}).card := by
    change Fintype.card Q+2<11+3*16+(SplitWindow.pool c B).card
    omega
  exact noVia 16 (by decide) le_rfl rise (fun out =>
    pairCellsOfPrice M reach e c ei onto 16 (fun u ul => perm u (by omega))
      x y ne rise out pen)

#print axioms iterate73
end LongReturns.Window57

namespace LongReturns.Boundary73
open Finset SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse Window55 Seven56 Window57
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Shorter73 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=73 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,5≤v.length → v.length≤16 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    ¬Two M e c (v.length-1) (v.length-1) →
    (∀ C, PairIn M 10 C → 1407<14*v.length+19*C) →
    (∀ z : List α, (univ.image (fun q => M.evalFrom q z)).card≤9 →
       561<21*v.length+6*z.length ∧
       ∀ E, PairIn M 9 E → 2277<8*v.length+6*z.length+13*E) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184

theorem fromShorter73 (rem : Shorter73) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 73≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine fromRemaining73 ?_ M hs a rank ge
  intro α I inst dec D h b r size reach e c ei onto entry v lo hi bad earlier small multi hard nine
  by_cases low : v.length≤16
  · exact rem D h b r size reach e c ei onto entry v lo low bad earlier small multi hard nine
  exact iterate73 D h b (by omega) reach e c ei onto entry v (by omega) bad earlier
    size (by omega) hi multi small hard

#print axioms fromShorter73
end LongReturns.Boundary73
