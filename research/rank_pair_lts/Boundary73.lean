import ThreeLeft
import Large74

/-! A joint price for the last two drops at 73 states, with either no discount or 23 units off the ten-set cost. -/
namespace LongReturns.Seven56
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55
open SplitWindow (relax)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem tail73 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=73)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bot : 5≤v.length) (depth : v.length≤21) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (h : ℕ) (caseH : h=0 ∨ (h=23 ∧ 20≤v.length))
    (fee : PairIn M 10 (v.length+Fintype.card Q-7-h))
    (star : h=0 → ¬Two M e c (v.length-1) (v.length-1) →
      20≤v.length ∧ ∀ B : ℕ,v.length+1≤B → PairIn M 3 B →
        PairIn M 2 (B+8*(67-3*v.length)+Fintype.card Q)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
  have le : h≤23:=by omega
  have pos : 1≤v.length:=by omega
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  have lo : k<v.length:=by omega
  let u10:=a::(v++[a])
  have l10 : u10.length=d+2 := by simp [u10,d]
  have r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10 := by
    let X := univ.image (ret M e c v)
    have low : X.card≤10 := by
      have up := X.card_le_univ
      by_contra! fail
      have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
        change X.card=_
        rw [card_univ,Fintype.card_fin]
        rw [Fintype.card_fin] at up
        omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q u10) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show u10=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p10 := fee
  obtain ⟨u9,l9,r9⟩:=Prices56.advance M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14-1*h) :=
    relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=Prices56.advance M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19-1*h) :=
    relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=Prices56.advance M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22-1*h) :=
    relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=Prices56.advance M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23-1*h) :=
    relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=Prices56.advance M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22-1*h) :=
    relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=Prices56.advance M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (4*d+9*n-28-2*h) :=
    relax (twoWords M hs 4 (by decide) (by omega) u9 [a] r9 rank _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨u3,l3,r3⟩:=Prices56.advance M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (9*d+17*n-66-5*h) :=
    relax (threeExtra M hs 3 (by decide) (by omega) u7 u10 r7 r10 _ p4) (by omega)
  have good (w : List α) (sz : w.length≤k) := earlier w (sz.trans_lt lo)
  have head : u3.length+133+8*h≤12*d+30*n := by
    clear * - size n d h le l10 l9 l8 l7 l6 l5 l4 l3 bot depth
    omega
  have joint : ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j≤5184 := by
    by_cases tr : Trans M e c k
    · refine ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,?_⟩
      clear * - head size n d h le bot depth k
      omega
    by_cases chain : Two M e c k k
    · obtain ⟨i,j,pi,pj,bound⟩:=lastPrices M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9
        (by clear * - size n d h le bot depth k;omega)
        (by clear * - size n d h le bot depth k l10;omega)
      refine ⟨_,_,pi,pj,?_⟩
      clear * - head bound size n d h le bot depth k
      omega
    rcases caseH with zero|full
    · obtain ⟨high,low⟩:=star zero chain
      refine ⟨_,_,p3,low _ (by omega) p3,?_⟩
      clear * - high head size n d h le bot depth k
      omega
    let l:=66-3*d
    have p:=thirdPrice M hs a reach e c ei onto entry v earlier l (by omega)
      (by omega) chain _ _ p3 p5
    refine ⟨_,_,p3,p,?_⟩
    clear * - head size n d h full bot depth k l
    omega
  obtain ⟨i,j,pi,pj,bound⟩:=joint
  obtain ⟨u2,l2,r2⟩:=Prices56.advance M 3 _ pi u3 r3
  obtain ⟨w,wl,hw⟩:=Prices56.advance M 2 _ pj u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms tail73
end LongReturns.Seven56

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem gap73 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (eq : Fintype.card Q=73) (lo : 20≤v.length) (hi : v.length≤21)
    (multi : ¬Two M e c (v.length-1) (v.length-1))
    (ten : PairIn M 10 (v.length+60)) (miss : ¬PairIn M 10 (v.length+43)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
  let m : ℕ := 13
  have bm : 12≤ m := by decide
  have md : m≤v.length-1 := by omega
  let d:=v.length
  let k:=d-1
  let L:=40
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+43 by omega]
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
  have last (s : ℕ) (lb : 12≤ s) (ub : s≤16)
      (route : (¬Trans M e c s ∧ Two M e c s s) ∨ (Invar M e c s B ∧ Via s)) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 6 (by omega) (.inr (relax ten (by omega)))
      s (by omega) (by omega) route
    exact ⟨w,hw,by omega⟩
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    md (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact (multi two.2).elim
  by_cases via : Via m
  · exact last m bm (by decide) (.inr ⟨st,via⟩)
  rcases Row56.risePair M a e c entry v x y ne hit k L (by omega) (by omega)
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

#print axioms gap73
end LongReturns.Window57

namespace LongReturns.Boundary73
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven Window55 Seven56
open LowWord.Reuse
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 2500000 in
theorem lastTwo73 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=73)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (lo : 20≤v.length) (hi : v.length≤21)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (small : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
  let d:=v.length
  let k:=d-1
  let l:=66-3*d
  have perm (u : List α) (h : u.length≤k) := earlier u (by omega)
  by_cases deep : PairIn M 10 (d+43)
  · exact tail73 M hs a size reach e c ei onto entry v (by omega) hi bad earlier 23 (.inr ⟨rfl,lo⟩)
      (relax deep (by omega)) (by intro h;omega)
  have p10:=start M hs _ 10 (by decide) (by omega) small
  by_cases two : Two M e c k k
  · refine tail73 M hs a size reach e c ei onto entry v (by omega) hi bad earlier 0 (.inl rfl)
      (relax p10 (by simp only [List.length_cons,List.length_append,List.length_nil];omega)) ?_
    intro _ neg
    exact (neg two).elim
  by_cases good : PairIn M 10 (d+60)
  · exact Window57.gap73 M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      size lo hi two good deep
  have hit : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,eq,ne⟩:=bad
    exact ⟨x,y,ne,eq⟩
  obtain ⟨x,y,ne,eq⟩:=hit
  have no : ¬PairIn M (Fintype.card (Fin 11)-1) (57+v.length+3) := by
    rw [Fintype.card_fin,show 57+v.length+3=d+60 by omega]
    exact good
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne eq k l 57
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm no
  have fx (u : List α) (h : u.length≤l) := (fixed u h).1
  have fy (u : List α) (h : u.length≤l) := (fixed u h).2
  refine tail73 M hs a size reach e c ei onto entry v (by omega) hi bad earlier 0 (.inl rfl)
    (relax p10 (by simp only [List.length_cons,List.length_append,List.length_nil];omega)) ?_
  intro _ multi
  refine ⟨lo,?_⟩
  intro B bl p3
  have cell:=nineCell M reach e c ei onto l k (by omega) (by omega) perm multi x y ne fx fy
  have cheap : Cheap M B (e x) (e y) := by
    refine ⟨v++[a],by simp;omega,?_⟩
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.step _ a=M.step _ a
    rw [entry,entry]
    exact congrArg e eq
  exact relax (starPair M hs reach a e c onto entry l x y ne fx cell B p3 cheap) (by omega)

#print axioms lastTwo73
end LongReturns.Boundary73
