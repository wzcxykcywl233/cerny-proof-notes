import PriceEleven

/-! Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 12≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+737≤60*b.length+51*u11.length+110*Fintype.card Q := by
  have p11:=start M hs u11 11 (by decide) (by omega) r11
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 12 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 12 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 12 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 12 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs b 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem twelve (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 12≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1298≤162*b.length+161*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms twelveTwo
#print axioms twelve

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem thirteenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u12 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13)
    (r12 : (univ.image (fun q => M.evalFrom q u12)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1105≤91*b.length+64*u12.length+154*Fintype.card Q := by
  have p12:=start M hs u12 12 (by decide) (by omega) r12
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 13 10 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 13 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 13 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 13 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 13 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs u12 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r12 _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs u12 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem thirteen (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1873≤219*b.length+218*Fintype.card Q := by
  have p:=start M hs b 13 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 13 _ p b rank
  obtain ⟨w,hw,wl⟩:=thirteenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms thirteenTwo
#print axioms thirteen

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 14≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1789≤130*b.length+89*u13.length+218*Fintype.card Q := by
  have p13:=start M hs u13 13 (by decide) (by omega) r13
  obtain ⟨u12,l12,r12⟩:=advance M 13 _ p13 u13 r13
  have p12:=reuse M hs b 12 14 11 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p13
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 14 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 14 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 14 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 14 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 14 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs u12 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r12 _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 u13
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have c13:=Palette55.step M hs b 13 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c11
  have p2:=AffinePrices.payRank M hs b 14 _ (by omega) (by omega) c13
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem fourteen (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 14≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2946≤308*b.length+307*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms fourteenTwo
#print axioms fourteen

end LongReturns.Prices56
