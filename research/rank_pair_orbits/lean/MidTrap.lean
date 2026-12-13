import ThreeExtra
import CheapTrap
import NearWindow

/-! One failed price at the entrance is paid for at the end. -/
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
theorem middleTrap (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*Fintype.card Q := by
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

  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)

  have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];clear * - ge;omega) good
  let L:=2*k+1
  let H:=n-11-2*k
  have route (q : ℕ) (ub : q≤H) (p10 : PairIn M 10 (d+n-7-q))
      (cases' : q=H ∨ (q=0 ∧ ¬PairIn M 10 (L+v.length+3))) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*n := by
    have p9 : PairIn M 9 (d+2*n-14-q) :=
      relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];clear * - ge ub;omega)
    obtain ⟨base9,bl,br⟩:=rise M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=rise M 9 _ p9 base9 br
    let Y:=2*d+n-5-q
    let Z:=3*d+3*n-19-2*q
    let P:=d+3*n-19-q
    have l9 : base9.length≤Y := by clear * - ge ub lo bound bl ul;omega
    have zl : u8.length≤Z := by clear * - ge ub lo bound l8 l9;omega
    have pbig : n≤P := by clear * - ge ub lo bound;omega
    have p8 : PairIn M 8 P := relax (reuse M hs [a] 8 11 6 (by decide) (by clear * - ge;omega)
      (by decide) (by decide) (by decide) ra _ p9) (by rw [List.length_singleton];clear * - ge ub lo bound;omega)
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
      relax (twoWords M hs 4 (by decide) (by clear * - ge;omega) base9 [a] br ra _ p5)
        (by rw [List.length_singleton];clear * - ge l9 pbig;omega)
    obtain ⟨u3,l3,r3⟩:=rise M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (2*P+7*n+2*d+Z+Y-4) :=
      relax (threeExtra M hs 3 (by decide) (by clear * - ge;omega) u7 u r7 ru _ p4) (by clear * - ge l7 zl ul pbig;omega)

    have pay (t s : ℕ) (h3 : PairIn M 3 t) (h2 : PairIn M 2 s)
        (ts : Z+P+(P+n-3)+(P+2*n-4)+(P+3*n+d-3)+(P+5*n+d+Y-4)+t+s+367≤76*n) :
        ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*n := by
      obtain ⟨u2,l2,r2⟩:=rise M 3 _ h3 u3 r3
      obtain ⟨w,wl,hw⟩:=rise M 2 _ h2 u2 r2
      exact ⟨w,sync_of_one M hw,by clear * - ge zl l7 l6 l5 l4 l3 l2 ts wl;omega⟩
    rcases cases' with top|⟨zero,fail⟩
    · have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
          t+s≤2*(2*P+7*n+2*d+Z+Y-4)+3*(k+1)+n := by
        by_cases tr : Trans M e c k
        · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by clear * - ge bound lo top;omega⟩
        exact lastPrices M hs reach a e c ei onto entry k good tr two
          u ru (by clear * - ge;omega) _ _ _ _ _ p3 p5 p4 p7 p9
          (by clear * - ge bound lo top;omega) (by clear * - ge bound lo top ul;omega)
      obtain ⟨t,s,h3,h2,ts⟩:=prices
      exact pay t s h3 h2 (by clear * - ge bound lo top ts;omega)
    rcases cheapTrap M hs reach a e c ei onto entry v bad k L le_rfl good two fail _
      (by clear * - ge lo bound zero;omega) p4 with hit|none
    · exact pay _ _ p3 hit (by clear * - ge bound lo zero;omega)
    exact pay _ _ none (OddCycle.ten M hs (by omega) u ru _ _ _ _ none p5 p7 p9)
      (by clear * - ge bound lo zero ul;omega)
  by_cases hp : PairIn M 10 (L+v.length+3)
  · exact route H le_rfl (relax hp (by clear * - ge bound lo;omega)) (Or.inl rfl)
  exact route 0 (Nat.zero_le _) (relax (start M hs u 10 (by decide) (by omega) ru)
    (by clear * - ge ul;omega)) (Or.inr ⟨rfl,hp⟩)

#print axioms middleTrap
end LongReturns.Seven56
