import ElevenFrom90
import ElevenPalette
import Fourteen

/-! The threshold 89 is conditional on two finite palette lemmas.
No instance of these lemmas is postulated here. -/
namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1500000 in
theorem strongBelow90 (graph : Palette55.Boundary) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 89 (Fintype.card Q) := by
  by_cases top : 90≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact elevenFrom90 M hs a rank.le top
  have floor : (if Fintype.card Q<89 then 7743 else 7744+176*(Fintype.card Q-89))≤cap 89 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 89 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=Palette55.elevenTwo M hs graph ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 89 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 80≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=orbitMiddle M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-3*(v.length-1)+1
  obtain ⟨z,hz,zl⟩:=withThree14 M hs a bot reach e c ei onto entry v (by omega) bad earlier
    l (by split at floor <;> omega) (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom89 (graph : Palette55.Boundary) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 89≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 89 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongBelow90 graph D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strongBelow90
#print axioms elevenFrom89
end LongReturns.Window55

