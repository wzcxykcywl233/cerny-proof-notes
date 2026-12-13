import TwoWords
import LastPrices
import NearWindow

/-! Use the near-window dichotomy to reach eight states, then price the
last pair through the one- or two-orbit lemma at radius k. The two
branches keep separate prices Z, Y and P for the prefixes and eight-set
collision. The final bill also accounts for the two prices chosen jointly at the end. -/
namespace LongReturns.Seven56
open Window55
open NearWindow SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (relax)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem rise (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem middleDouble (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1900≤404*Fintype.card Q := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=(n-11)/3+1
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 11) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤10:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 11)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 11))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤11:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 10 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤9 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 10 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p10 : PairIn M 10 (d+n-7) :=
    relax (start M hs u 10 (by decide) (by omega) ru) (by omega)
  have p9 : PairIn M 9 (d+2*n-14) :=
    relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];clear * - ge;omega)
  obtain ⟨base9,bl,br⟩:=rise M 10 _ p10 u ru
  have finish (Z P Y : ℕ) (zbig : 33*n≤10*Z) (pbig : 11*n≤4*P) (ybig : 13*n≤10*Y)
      (u9 : List α) (l9 : u9.length≤Y) (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
      (u8 : List α) (l8 : u8.length≤Z) (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8)
      (p8 : PairIn M 8 P)
      (budget : 5*(3*Z+9*P+4*d+26*n+5*Y+3*(k+1))+1770≤404*n) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1900≤404*n := by
    obtain ⟨u7,l7,r7⟩:=rise M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      relax (reuse M hs [a] 7 11 4 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u6,l6,r6⟩:=rise M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      relax (reuse M hs [a] 6 11 2 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u5,l5,r5⟩:=rise M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      relax (reuse M hs u 5 10 1 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ru _ p6) (by clear * - ge ul pbig;omega)
    obtain ⟨u4,l4,r4⟩:=rise M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+5*n+d+Y-4) :=
      relax (twoWords M hs 4 (by decide) (by clear * - ge;omega) u9 [a] r9 ra _ p5)
        (by rw [List.length_singleton];clear * - ge l9 pbig;omega)
    obtain ⟨u3,l3,r3⟩:=rise M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (2*P+7*n+d+Z+2*Y-6) :=
      relax (twoWords M hs 3 (by decide) (by clear * - ge;omega) u7 u9 r7 r9 _ p4) (by clear * - ge l7 l8 l9 pbig;omega)
    have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
        t+s≤2*(2*P+7*n+d+Z+2*Y-6)+3*(k+1)+n := by
      by_cases tr : Trans M e c k
      · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by clear * - ge bound zbig pbig ybig;omega⟩
      have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];clear * - ge;omega) good
      exact lastPrices M hs reach a e c ei onto entry k good tr two
        u ru (by clear * - ge;omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by clear * - ge zbig pbig ybig;omega) (by clear * - ge zbig pbig ybig ul bound;omega)
    obtain ⟨t,s,h3,h2,ts⟩:=prices
    obtain ⟨u2,l2,r2⟩:=rise M 3 _ h3 u3 r3
    obtain ⟨w,wl,hw⟩:=rise M 2 _ h2 u2 r2
    exact ⟨w,sync_of_one M hw,by clear * - ge budget l8 l7 l6 l5 l4 l3 l2 ts wl pbig;omega⟩
  by_cases early : 35*d+105≤14*n
  · obtain ⟨u8,l8,r8⟩:=rise M 9 _ p9 base9 br
    have p8 := reuse M hs [a] 8 11 6 (by decide) (by clear * - ge lo early bound;omega)
      (by decide) (by decide) (by decide) ra _ p9
    exact finish (3*d+3*n-19) (d+3*n-19) (2*d+n-5) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega)
      base9 (by clear * - ge bl ul;omega) br
      u8 (by clear * - ge bl ul l8;omega) r8 (relax p8 (by rw [List.length_singleton];clear * - ge;omega)) (by clear * - ge lo early bound;omega)
  let m:=d-1
  let j:=n-10-2*m
  let A:=2*d+k+2
  let C:=4*n-4*d-29
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j k m A C
    (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega)
  rcases one with small|large
  · obtain ⟨y,yl,ry⟩:=keep _ small
    have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto A small
    have q:=reuse M hs [a] 8 11 6 (by decide) (by clear * - ge lo early bound;omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
    refine finish (d+2*A+n-5) (A+2*n-12) (d+A+2) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega)
      y (by clear * - ge yl ul;omega) ry
      (y++t) ?_ ?_ (relax q ?_) (by clear * - ge lo early bound;omega)
    · simp at tl ⊢;clear * - ge tl yl ul lo early bound;omega
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp;clear * - ge;omega
  · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first large
    have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto C large
    exact finish (2*d+n+C-5) (C+n-5) (2*d+n-5) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega) (by clear * - ge lo early bound;omega)
      base9 (by clear * - ge bl ul;omega) br
      z (by clear * - ge hl zl lo early bound;omega) red (relax p (by simp;clear * - ge lo early bound;omega)) (by clear * - ge lo early bound;omega)

#print axioms middleDouble
end LongReturns.Seven56
