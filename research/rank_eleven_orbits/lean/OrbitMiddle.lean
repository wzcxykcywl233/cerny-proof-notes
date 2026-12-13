import LastPrices
import NearWindow

/-! Use the near-window dichotomy to reach eight states, then price the
last pair through the one- or two-orbit lemma at radius k. The two
branches keep separate prices Z and P for the prefix and eight-set
collision. The final bill also accounts for the two prices chosen jointly at the end. -/
namespace LongReturns.Window55
open NearWindow SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (relax)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem orbitMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+2285≤441*Fintype.card Q := by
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
      (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];omega)
  have finish (Z P : ℕ) (zbig : 3*n≤Z) (pbig : 2*n≤P)
      (u8 : List α) (l8 : u8.length≤Z) (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8)
      (p8 : PairIn M 8 P)
      (budget : 5*(6*Z+11*P+4*d+23*n+3*(k+1))+2135≤441*n) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+2285≤441*n := by
    obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];omega)
    obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];omega)
    obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      relax (reuse M hs u 5 10 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) ru _ p6) (by omega)
    obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+4*n+d+Z-4) :=
      relax (reuse M hs u8 4 8 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r8 _ p5) (by omega)
    obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (3*P+6*n+d+2*Z-8) :=
      relax (reuse M hs u6 3 6 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r6 _ p4) (by omega)
    have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
        t+s≤2*(3*P+6*n+d+2*Z-8)+3*(k+1)+n := by
      by_cases tr : Trans M e c k
      · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by omega⟩
      have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];omega) good
      exact lastPrices M hs reach a e c ei onto entry k good tr two
        u ru (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
    obtain ⟨t,s,h3,h2,ts⟩:=prices
    obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ h3 u3 r3
    obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ h2 u2 r2
    exact ⟨w,sync_of_one M hw,by omega⟩
  by_cases early : 35*d+105≤14*n
  · obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
    have p8 := reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p9
    exact finish (3*d+3*n-19) (d+3*n-19) (by omega) (by omega)
      u8 (by omega) r8 (relax p8 (by rw [List.length_singleton];omega)) (by omega)
  let m:=d-1
  let j:=n-10-2*m
  let A:=2*d+k+2
  let C:=4*n-4*d-29
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j k m A C
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases one with small|large
  · obtain ⟨y,yl,ry⟩:=keep _ small
    have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto A small
    have q:=reuse M hs [a] 8 11 6 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
    refine finish (d+2*A+n-5) (A+2*n-12) (by omega) (by omega)
      (y++t) ?_ ?_ (relax q ?_) (by omega)
    · simp at tl ⊢;omega
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp;omega
  · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first large
    have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto C large
    exact finish (2*d+n+C-5) (C+n-5) (by omega) (by omega)
      z (by omega) red (relax p (by simp;omega)) (by omega)

#print axioms orbitMiddle
end LongReturns.Window55
