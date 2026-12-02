import TenProperRankFive
import TenStrongRankFive

/-! A ten-state complete synchronizing DFA with an original letter of rank
at most five has a reset word of length at most 81. The alphabet is arbitrary. -/
namespace RankFiveTen
open Finset CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card≤5)
    (n : Fintype.card Q=10) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  by_cases all : D=univ
  · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w=y := by
      have mem (q : Q) : q∈D := by simp [all]
      obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
      exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val h⟩
    by_cases full : (univ.image (fun q => M.step q a)).card=5
    · exact TenStrongRankFive.strong M hs reach n a full
    · have rank : (univ.image (fun q => M.evalFrom q [a])).card≤4 := by
        simpa using (show (univ.image (fun q => M.step q a)).card≤4 by omega)
      obtain ⟨w,hw,hl⟩ := small_short_entrance M hs a ha [a] rank 79
        (Or.inr (Or.inl ⟨n,by simp,rfl⟩))
      exact ⟨w,hw,by omega⟩
  · have proper : D.card < Fintype.card Q := by
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ D,all⟩)
    exact TenProperRankFive.proper_terminal_ten M hs a ha n D d closed proper syncD

#print axioms reset
end RankFiveTen
