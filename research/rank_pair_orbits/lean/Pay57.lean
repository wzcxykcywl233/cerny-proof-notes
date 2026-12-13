import ClosedPrice
import FirstMove
import NineCosts
import PairOrNine
import DoubleCapacity
import WideCells

/-! A ten-set estimate at saving t is available. Failure at a larger
saving h constrains both the physical balls and the remaining prices. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


def Fits (n d B t h m l H : ℕ) : Prop :=
  t≤6 ∧ h+3≤d ∧ l+h+2≤d ∧ l≤ m ∧ m+1≤d ∧ d+1≤2*(m+1) ∧
  30*d+10*(m+1)+65*n≤B+265+18*t ∧
  (n<11+3*m+(d-1)+l ∨
    (m≤H ∧ 2*H+1≤n-10-h ∧ n<11+3*m+l+(n-10-h-H-1) ∧
      n<11+2*m+l+2*H ∧
      46*d+60*n+26*H≤B+155+19*t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pay (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (B t h m l H : ℕ) (fit : Fits (Fintype.card Q) v.length B t h m l H)
    (ten : PairIn M 10 (v.length+Fintype.card Q-7-t))
    (miss : ¬PairIn M 10 (v.length+Fintype.card Q-7-h)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
  obtain ⟨t4,h3,lh,lm,md,dm,close,room⟩:=fit
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  let L:=n-10-h
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+Fintype.card Q-7-h by omega]
    exact miss
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩:=bad
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit k l L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have fx (u : List α) (ul : u.length≤l) := (fixed u ul).1
  have wide:=Row56.dynamicPair M reach a e c onto entry (by decide) v x y ne hit k L
    (by omega) (by rw [Fintype.card_fin];omega) perm
    (fun u ul => fixed u (by omega)) fail
  have st : Invar M e c m ({x,y} : Finset (Fin 11)) :=
    fun u ul => wide u (by omega)
  by_cases via : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c m A ∧ Cell M e c m C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ
  · obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth
      (fun inj => ne (inj hit)) earlier x y ne hit t t4 (.inr ten) m md dm (.inr ⟨st,via⟩)
    exact ⟨w,hw,by omega⟩
  rcases room with small|⟨mh,hl,cap,smaller,payable⟩
  · exact (via (wideCells M reach e c ei onto l k m (by omega) (by omega) small perm x y ne fx wide)).elim
  have no : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ :=
    fun yes => via (fun neg => (neg yes).elim)
  rcases pairOrAll M reach e c ei onto l m (L-H-1) lm (by omega) cap good x y ne fx st no
      with parts|all
  · exact (via (fun _ => parts)).elim
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (L-H-1) H L (by omega) all fail
  rcases pairOrDoubleExit M reach e c ei onto l m H lm mh smaller good x y ne fx st no pres
      with parts|exit
  · exact (via (fun _ => parts)).elim
  have price:=quotient9 M a e c ei entry v x y ne hit vr H pres exit _ ten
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

#print axioms pay
end LongReturns.Window57
