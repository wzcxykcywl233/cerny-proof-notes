import ThreeExtra
import PriceEleven

/-! Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+260≤33*b.length+21*u9.length+53*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+449≤75*b.length+74*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms tenExtraTwo
#print axioms tenExtra

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenExtraLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+257≤36*b.length+19*u9.length+54*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenExtraLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+428≤74*b.length+73*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenExtraLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms tenExtraLongTwo
#print axioms tenExtraLong

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem elevenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+405≤41*b.length+33*u10.length+73*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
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

theorem elevenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+735≤107*b.length+106*Fintype.card Q := by
  have p:=start M hs b 11 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms elevenExtraTwo
#print axioms elevenExtra

end LongReturns.Prices56
