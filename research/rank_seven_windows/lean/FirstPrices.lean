import FirstGate

/-! Two independent low-rank words. In the short first-return regime
the second one improves both the actual prefix and later pair prices. -/
namespace LongReturns.OrbitWindow
open Finset LowWord.Reuse ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem eightEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8 ≤ Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 122 ≤ 15*u7.length + 15*b.length + 29*Fintype.card Q := by
  have p7 := start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

#print axioms eightEarly

theorem nineEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9 ≤ Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card ≤ 8) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 215 ≤ 22*u8.length + 23*b.length + 44*Fintype.card Q := by
  have p8 := start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 9 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

#print axioms nineEarly

theorem tenEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10 ≤ Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card ≤ 9) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 368 ≤ 29*u9.length + 38*b.length + 66*Fintype.card Q := by
  have p9 := start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 u9 r9
  have p8 := reuse M hs b 8 10 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

#print axioms tenEarly

end LongReturns.OrbitWindow
