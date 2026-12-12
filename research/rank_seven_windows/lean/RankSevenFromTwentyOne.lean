import SevenRange
import SplitReset
import Middle

/-! Rank at most seven, starting at 21 states, without a connectivity hypothesis. -/
namespace RankSevenFromTwentyOne
open Finset LongReturns LongReturns.OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (lo : 18≤Fintype.card Q) (hi : Fintype.card Q≤27) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap (Fintype.card Q) := by
  rcases classify M hs a rank reach lo hi with good | mid | low
  · exact good
  · obtain ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,miss,ll,hh,_⟩:=mid
    obtain ⟨w,hw,wl⟩:=SplitWindow.nonFull22 M hs a (by omega) reach e c ei onto entry v bad
      (by omega) earlier miss
    exact ⟨w,hw,by rw [show Fintype.card Q=22 by omega];exact wl.trans (by decide)⟩
  · obtain ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,miss,ll,hh,_⟩:=low
    obtain ⟨w,hw,wl⟩:=SplitWindow.middle M hs a ll hh reach e c ei onto entry v bad dd uu earlier miss
    exact ⟨w,hw,by simpa only [cap,if_pos hh] using wl⟩

theorem square (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 21≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine SevenSplice.assemble M hs a rank 21 (by decide) (by decide) ge ?_ ?_
  · intro I _ _ D h r reach lo hi
    obtain ⟨w,hw,b⟩:=strong D h a r reach (by omega) hi
    exact ⟨w,hw,b.trans (squareCap _ lo hi)⟩
  · intro I _ _ D h r reach hi deep
    have p : (21-1:ℕ)^2=400 := by decide
    rw [p] at deep ⊢
    obtain ⟨w,hw,b⟩:=strong D h a r reach (by omega) (by omega)
    rw [cap,if_pos (by omega)] at b
    exact ⟨w,hw,by omega⟩

#print axioms strong
#print axioms square
end RankSevenFromTwentyOne
