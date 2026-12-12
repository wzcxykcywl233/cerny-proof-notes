import Threshold
import OddPrices
import OddEdges
import Nearby

/-! A square bound from 47 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongNine (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=9)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 47 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<47 then 2115 else 2116+92*(Fintype.card Q-47))≤cap 47 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 47 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 9 (by decide) rank
  by_cases late : (Fintype.card Q-9)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=nineExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.nineTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 47 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : Fintype.card Q=47 ∧ 19≤v.length ∧ v.length≤20 := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=nineMiddle47 M hs a ge cases.1.le reach e c ei onto entry v bad earlier
    cases.2.1 cases.2.2
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem nineFrom47 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 47≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 9 47 40 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongNine D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.eight D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strongNine
#print axioms nineFrom47
end LongReturns.Window54
