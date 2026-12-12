import OddCycle

/-! Odd-cycle prices for one low-rank word, or two independent words.
Compared with repeatedly billing a four-point prefix, this saves the
prices of all even-cardinality drops from six onward. -/
namespace LongReturns.OddPrices
open Finset ChromaticFive LowWord.Reuse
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
theorem sixTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b u5 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (r5 : (univ.image (fun q => M.evalFrom q u5)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+32≤6*b.length+6*u5.length+11*Fintype.card Q := by
  have p5:=start M hs u5 5 (by decide) (by omega) r5
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 6 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs b 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) b rank _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤18*b.length+17*Fintype.card Q-62 := by
  have p:=start M hs b 6 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 6 _ p b rank
  obtain ⟨w,hw,wl⟩:=sixTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms sixTwo
#print axioms six

set_option maxRecDepth 4096 in
theorem sevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+59≤8*b.length+10*u6.length+17*Fintype.card Q := by
  have p6:=start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 7 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 7 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) u6 r6 _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤28*b.length+27*Fintype.card Q-119 := by
  have p:=start M hs b 7 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 7 _ p b rank
  obtain ⟨w,hw,wl⟩:=sevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms sevenTwo
#print axioms seven

set_option maxRecDepth 4096 in
theorem eightTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+111≤15*b.length+13*u7.length+27*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) b rank _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤41*b.length+40*Fintype.card Q-202 := by
  have p:=start M hs b 8 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms eightTwo
#print axioms eight

set_option maxRecDepth 4096 in
theorem nineTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+191≤21*b.length+20*u8.length+40*Fintype.card Q := by
  have p8:=start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 9 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 9 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) u8 r8 _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤61*b.length+60*Fintype.card Q-351 := by
  have p:=start M hs b 9 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 9 _ p b rank
  obtain ⟨w,hw,wl⟩:=nineTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms nineTwo
#print axioms nine

set_option maxRecDepth 4096 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+330≤35*b.length+26*u9.length+60*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) b rank _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤87*b.length+86*Fintype.card Q-564 := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms tenTwo
#print axioms ten

set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+535≤49*b.length+38*u10.length+86*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) u10 r10 _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤125*b.length+124*Fintype.card Q-915 := by
  have p:=start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

#print axioms elevenTwo
#print axioms eleven

end LongReturns.OddPrices
