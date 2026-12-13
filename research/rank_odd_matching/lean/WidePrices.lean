import PriceEleven

/-! Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem eightWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+91≤16*b.length+10*u7.length+25*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 8 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have p2:=AffinePrices.payRank M hs b 8 _ (by omega) (by omega) c7
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eightWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+161≤36*b.length+35*Fintype.card Q := by
  have p:=start M hs b 8 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms eightWideTwo
#print axioms eightWide

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+260≤31*b.length+23*u9.length+53*Fintype.card Q := by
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
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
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

theorem tenWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+467≤77*b.length+76*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms tenWideTwo
#print axioms tenWide

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+692≤65*b.length+46*u11.length+110*Fintype.card Q := by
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
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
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

theorem twelveWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1198≤157*b.length+156*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms twelveWideTwo
#print axioms twelveWide

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1723≤136*b.length+83*u13.length+218*Fintype.card Q := by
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
  have p6:=Seven56.twoWords M hs 6 (by decide) (by omega) u13 b
    (by omega) (by omega) _ p7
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

theorem fourteenWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2802≤302*b.length+301*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms fourteenWideTwo
#print axioms fourteenWide

end LongReturns.Prices56
