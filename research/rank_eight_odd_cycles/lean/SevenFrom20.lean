import Threshold
import OddPrices
import SevenSmall
import SevenMid20

/-! A square bound from 20 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongSeven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 20 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<20 then 360 else 361+38*(Fintype.card Q-20))≤cap 20 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 20 _ (by decide) (by omega)
  by_cases big : 21≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact RankSevenFromTwentyOne.square M hs a rank.le big
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 7 (by decide) rank
  by_cases late : (Fintype.card Q-7)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=sevenSmallLate M hs reach a e c entry onto ge v bad earlier small (by omega) vd late
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.sevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 20 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : 19≤Fintype.card Q ∧ Fintype.card Q≤20 ∧ 6≤v.length ∧ v.length≤7 := by
    split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=sevenMid20 M hs a cases.1 cases.2.1 reach e c ei onto entry v bad earlier
    cases.2.2.1 cases.2.2.2
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem sevenFrom20 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 20≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 7 20 17 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongSeven D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.six D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strongSeven
#print axioms sevenFrom20
end LongReturns.Window54
