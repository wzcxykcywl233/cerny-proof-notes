import OddCycle
import NearWindow

/-! An odd cycle estimate pays for the last pair without replaying
the entire four-point word. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem finishFive (M : DFA α Q)
    (B5 B4 B3 B2 : ℕ) (p5 : PairIn M 5 B5) (p4 : PairIn M 4 B4)
    (p3 : PairIn M 3 B3) (p2 : PairIn M 2 B2)
    (z : List α) (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤z.length+B5+B4+B3+B2 := by
  obtain ⟨y,yl,yr⟩:=ChromaticFive.drop M _ _ p5 _ rz
  obtain ⟨x,xl,xr⟩:=ChromaticFive.drop M _ _ p4 _ yr
  obtain ⟨t,tl,tr⟩:=ChromaticFive.drop M _ _ p3 _ xr
  obtain ⟨s,sl,sr⟩:=ChromaticFive.drop M _ _ p2 _ tr
  exact ⟨z++y++x++t++s,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using sr),by
    simp only [List.length_append];omega⟩

theorem finishSeven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤8)
    (B7 B5 B4 B3 : ℕ) (p7 : PairIn M 7 B7) (p5 : PairIn M 5 B5) (p4 : PairIn M 4 B4)
    (p3 : PairIn M 3 B3) (z : List α) (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤z.length+2*B5+B4+2*B3+B7+Fintype.card Q := by
  have p2:=OddCycle.eight M hs ge [a] rank _ _ _ p3 p5 p7
  obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z rz
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤k) :
    ∃ u : List α,u.length≤b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card≤k-1 := by
  obtain ⟨u,ul,hu⟩:=ChromaticFive.drop M k B p _ rank
  exact ⟨b++u,by rw [List.length_append];omega,by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu⟩

theorem early (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤8)
    (u7 : List α) (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+96≤13*u7.length+27*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs [a] 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs [a] 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩:=finishSeven M hs ge a rank _ _ _ _ p7 p5 p4 p3 u5 r5
  simp only [List.length_singleton] at l5 wl
  exact ⟨w,hw,by omega⟩

#print axioms finishSeven
#print axioms early
end LongReturns.Window54
