import FirstGate
import Threshold
import OddPrices
import ElevenPrime
import MiddleEleven

/-! A square bound from 96 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongEleven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 96 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<96 then 9024 else 9025+190*(Fintype.card Q-96))≤cap 96 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 96 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 96 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : 88≤Fintype.card Q ∧ Fintype.card Q≤101 ∧ (Fintype.card Q-11)/3+1<v.length := by
    split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=SplitEleven.middle M hs a cases.1 cases.2.1 reach e c ei onto entry v bad earlier
    cases.2.2 (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom96 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 96≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 96 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongEleven D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strongEleven
#print axioms elevenFrom96
end LongReturns.Window54
