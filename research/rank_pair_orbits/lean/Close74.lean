import Bottom74
import Table74
import Close75

/-! Strong components below size 74 are covered by the stronger
numerical margin in price75. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


theorem short74 : Short 74 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  by_cases eq : Fintype.card Q=74
  · have sol : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
      by_cases first : v.length≤9
      · exact bottom74 M hs a lo reach e c ei onto entry v depth bad earlier r10 eq first
      exact fromTen M hs a lo reach e c ei onto entry v depth bad earlier r10 eq (by omega)
    obtain ⟨w,hw,wl⟩:=sol
    exact ⟨w,hw,by norm_num;omega⟩
  obtain ⟨w,hw,wl⟩:=price75 M hs a lo reach e c ei onto entry v depth bad earlier r10 (by omega)
  rw [if_pos (by omega : Fintype.card Q≤73)] at wl
  exact ⟨w,hw,by norm_num;omega⟩

theorem elevenFrom74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 74≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  lift57 74 (by decide) (by decide) short74 (fun D h b r t => elevenFrom75 D h b r t) M hs a rank ge

#print axioms short74
#print axioms elevenFrom74
end LongReturns.Window57
