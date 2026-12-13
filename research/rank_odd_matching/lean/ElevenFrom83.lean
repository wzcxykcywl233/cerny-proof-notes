import ElevenFrom89
import Early56
import FastMiddle
import Late56Plus
import LowerPrices

/-! The three depth ranges for the exact-rank component, then the
terminal component and the lower-rank case. -/
namespace LongReturns.Seven56
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven Window55
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1500000 in
theorem strong83 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 83 (Fintype.card Q) := by
  by_cases top : 89≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact Window55.elevenFrom89 (Palette55.boundaryOfCover Prices56.shortOdd56) M hs a rank.le top
  have floor : (if Fintype.card Q<83 then 6723 else 6724+164*(Fintype.card Q-83))≤cap 83 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 83 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=late56Plus M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=Prices56.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 83 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 64≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=middleDouble M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-3*(v.length-1)+1
  obtain ⟨z,hz,zl⟩:=Seven56.withThree14 M hs a bot reach e c ei onto entry v (by omega) bad earlier
    l (by split at floor <;> omega) (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom83 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 83≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 83 79 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strong83 D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=Prices56.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strong83
#print axioms elevenFrom83
end LongReturns.Seven56


