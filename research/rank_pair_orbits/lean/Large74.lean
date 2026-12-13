import Switch75
import RisePair
import PairOrNine
import DoubleCapacity
import NineCosts

/-! Use two radii. At radius 13, a swap promotes the pair to
radius 16. Without a swap, two disjoint balls already suffice. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

def LargePlan (d t h m H : ℕ) : Prop :=
  13≤d ∧ 12≤ m ∧ m≤d-1 ∧ m≤13 ∧ h+m+1+(d-1)≤64 ∧ h+m<2*(d-1) ∧
  4≤t ∧ t≤10 ∧ 40*d≤784+18*min t 6 ∧
  ((m=13 ∧ 17≤d) ∨
    (m≤H ∧ 2*H+1≤64-h ∧ 74<11+3*m+(64-h-H-1) ∧ 74<11+2*m+2*H ∧
      46*d+26*H≤1044+19*t))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem large74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (t h m H : ℕ) (plan : LargePlan v.length t h m H)
    (ten : PairIn M 10 (v.length+67-t))
    (miss : ¬PairIn M 10 (v.length+67-h)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  obtain ⟨lo,bm,md,mt,budget,volume,tl,th,close,cases'⟩:=plan
  let d:=v.length
  let k:=d-1
  let L:=64-h
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+67-h by omega]
    exact miss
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
  have last (s : ℕ) (lb : 12≤ s) (ub : s≤k)
      (route : (¬Trans M e c s ∧ Two M e c s s) ∨ (Invar M e c s B ∧ Via s)) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit (min t 6) (by omega) (.inr (relax ten (by omega)))
      s (by omega) (by omega) route
    exact ⟨w,hw,by omega⟩
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    md (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact last k (by omega) le_rfl (.inl two)
  by_cases via : Via m
  · exact last m bm md (.inr ⟨st,via⟩)
  have no : ¬Cell M e c m Bᶜ := fun yes => via (fun neg => (neg yes).elim)
  rcases cases' with ⟨rfl,big⟩|⟨mh,hl,cap,smaller,payable⟩
  · rcases Row56.risePair M a e c entry v x y ne hit k L (by omega) (by omega)
        perm st fail with fx|rise
    · exact (via (pairCells M reach e c ei onto 13 13 le_rfl (by omega)
        good x y ne fx st)).elim
    have bc : B.card=2:=card_pair ne
    have bp : B≠univ:=by intro he;rw [he,card_univ,Fintype.card_fin] at bc;omega
    have price:=(SplitWindow.growBall M reach e c ei onto 16 B
      (card_pos.mp (by omega)) bp rise).trans (card_le_card (SplitWindow.ballInside M e c 16 rise))
    have pen : Fintype.card Q+2<11+3*16+(SplitWindow.pool c {x,y}).card := by
      change Fintype.card Q+2<11+3*16+(SplitWindow.pool c B).card
      omega
    exact last 16 (by decide) (by omega) (.inr ⟨rise,fun out =>
      pairCellsOfPrice M reach e c ei onto 16 (fun u ul => perm u (by omega))
        x y ne rise out pen⟩)
  rcases freeLower M reach e c ei onto m good x y ne st no with parts|mass
  · exact (via (fun _ => parts)).elim
  have exit (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) :
      ∃ i∈U,∃ u : List α,u.length≤L-H-1 ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ctr:=cutCapacity M reach e c onto m (L-H-1) (by omega) good U un up stuck
    omega
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (L-H-1) H L (by omega) exit fail
  have out (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ui : Invar M e c H U := fun w wl =>
      reflectHoles _ x y ne (pres w wl) U same (fun i hi => stuck i hi w wl)
    have ctr:=doubleCutCapacity M reach e c onto m H mh U un up ui
    omega
  have price:=quotient9 M a e c ei entry v x y ne hit vr H pres out _ ten
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

#print axioms large74
end LongReturns.Window57
