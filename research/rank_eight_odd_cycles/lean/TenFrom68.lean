import Threshold
import OddPrices
import OddEdges
import Middle68
import Middle69

/-! A square bound from 68 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 68 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<68 then 4488 else 4489+134*(Fintype.card Q-68))≤cap 68 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 68 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 10 (by decide) rank
  by_cases late : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.tenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 68 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  by_cases smallN : Fintype.card Q≤68
  · have ranges : (Fintype.card Q=68 ∧ 26≤v.length ∧ v.length≤30) ∨
        (Fintype.card Q=67 ∧ 28≤v.length ∧ v.length≤29) := by split at floor <;> omega
    obtain ⟨z,hz,zl⟩:=NearWindow.tenMiddle68 M hs a reach e c ei onto entry v bad earlier ranges
    exact ⟨z,hz,by split at floor <;> omega⟩
  have ranges : (Fintype.card Q=69 ∧ 28≤v.length ∧ v.length≤30) ∨
      (Fintype.card Q=70 ∧ v.length=31) := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=NearWindow.tenMiddle69 M hs a reach e c ei onto entry v bad earlier ranges
  exact ⟨z,hz,by rw [cap,if_neg (by omega)];exact zl⟩

theorem tenFrom68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 68≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 10 68 60 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongTen D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.nine D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strongTen
#print axioms tenFrom68
end LongReturns.Window54
