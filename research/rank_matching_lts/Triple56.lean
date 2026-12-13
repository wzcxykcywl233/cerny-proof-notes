import ExtraEleven

/-! Refine the rank-11 price by separating the actual rank-nine word
from the universal price for a collision in a ten-set. The words are
independent. No connectivity hypothesis is needed. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem threeCosts (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (C : ℕ) (p10 : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+8*u10.length+6*u9.length+54*Fintype.card Q+13*C := by
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem threeWords (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u z : List α) (rb : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (rz : (univ.image (fun q => M.evalFrom q z)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+351≤41*b.length+21*u.length+6*z.length+67*Fintype.card Q := by
  have p:=start M hs u 10 (by decide) (by omega) ru
  obtain ⟨w,hw,wl⟩:=threeCosts M hs ge b u z rb ru rz _ p
  exact ⟨w,hw,by omega⟩

theorem withTen56 (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u : List α) (rb : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (C : ℕ) (p : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+14*u.length+54*Fintype.card Q+19*C := by
  obtain ⟨z,zl,rz⟩:=advance M 10 _ p u ru
  obtain ⟨w,hw,wl⟩:=threeCosts M hs ge b u z rb ru rz _ p
  exact ⟨w,hw,by omega⟩

#print axioms threeCosts
#print axioms threeWords
#print axioms withTen56
end LongReturns.Prices56
