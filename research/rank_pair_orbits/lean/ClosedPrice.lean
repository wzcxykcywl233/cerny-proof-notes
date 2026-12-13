import ThreeSix
import FastHole
import PairCells
import OneCell57
import Narrow78

/-! A uniform price for a collision pair invariant at the permutation
radius. In the two-complement-orbit case we may charge the triple
at a lower rate instead of using a lower pair price. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
theorem closedPrice (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bot : 1≤v.length) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (h : ℕ) (le : h≤6)
    (ten : h=0 ∨ PairIn M 10 (v.length+Fintype.card Q-7-h))
    (k : ℕ) (kd : k+1≤v.length) (vd : v.length+1≤2*(k+1))
    (route : (¬Trans M e c k ∧ Two M e c k k) ∨
      (Invar M e c k ({x,y}:Finset (Fin 11)) ∧
      (¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+265+18*h≤30*v.length+10*(k+1)+65*Fintype.card Q := by
  have pos : 1≤v.length:=by omega
  let n:=Fintype.card Q
  let d:=v.length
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
  have p10 : PairIn M 10 (d+n-7-h) := by
    rcases ten with zero|p
    · subst h
      apply SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10)
      omega
    exact p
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
  have joint : ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j+265+18*h≤30*d+10*(k+1)+65*n := by
    have viaTwo (nt : ¬Trans M e c k) (two : Two M e c k k) :
        ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j+265+18*h≤30*d+10*(k+1)+65*n := by
      obtain ⟨i,j,pi,pj,bound⟩:=lastPrices M hs reach a e c ei onto entry k good nt two
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9
        (by clear * - size n d h le bot depth k kd vd;omega)
        (by clear * - size n d h le bot depth k kd vd l10;omega)
      refine ⟨_,_,pi,pj,?_⟩
      clear * - head bound size n d h le bot depth k kd vd
      omega
    rcases route with ⟨nt,two⟩|⟨st,via⟩
    · exact viaTwo nt two
    by_cases cell : Cell M e c k ({x,y} : Finset (Fin 11))ᶜ
    · rcases oneCell M e c k good x y ne st cell with two|fix
      · have nt : ¬Trans M e c k := by
          intro tr
          obtain ⟨i,hi⟩:=cell.1
          obtain ⟨w,hw⟩:=tr i x
          exact mem_compl.mp (show x∈({x,y} : Finset (Fin 11))ᶜ from
            hw ▸ cellWord cell i hi w) (by simp)
        exact viaTwo nt two
      have cheap : Cheap M (9*d+17*n-66-5*h) (e x) (e y) :=
        pushReturn entry v (P:=0) (by omega) (by rw [hit];exact Cheap.refl _ _ _)
      refine ⟨_,_,p3,starPair M hs reach a e c onto entry k x y ne fix cell _ p3 cheap,?_⟩
      clear * - head size n d h le bot depth k kd vd
      omega
    obtain ⟨A,C,ca,cc,sum,_,union⟩:=via cell
    have cover (i : Fin 11) : i∈A ∨ i∈C ∨ i∈({x,y} : Finset (Fin 11)) := by
      by_cases ii : i∈({x,y} : Finset (Fin 11))
      · exact .inr (.inr ii)
      have h : i∈A∪C:=by rw [union];exact mem_compl.mpr ii
      exact (mem_union.mp h).imp_right Or.inl
    rcases twoOrbits M hs reach a e c onto entry k good v vd x y ne hit st
      A C ca cc cover sum _ _ p3 p4 (by omega) with triple | pair
    · have c3:=fourPaint M _ triple
      have c5:=globalStep M 4 _ _ (by decide) c3 p5
      have c7:=Palette55.step M hs [a] 7 11 (by decide) (by decide) rank
        (Prices56.shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
      have c9:=Palette55.step M hs [a] 9 11 (by decide) (by decide) rank
        (Prices56.shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
      have price:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
      refine ⟨_,_,triple,price,?_⟩
      clear * - head size n d h le bot depth k kd vd l10
      simp only [List.length_singleton]
      omega
    refine ⟨_,_,p3,pair,?_⟩
    clear * - head size n d h le bot depth k kd vd
    omega
  obtain ⟨i,j,pi,pj,bound⟩:=joint
  obtain ⟨u2,l2,r2⟩:=Prices56.advance M 3 _ pi u3 r3
  obtain ⟨w,wl,hw⟩:=Prices56.advance M 2 _ pj u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms closedPrice
end LongReturns.Window57
