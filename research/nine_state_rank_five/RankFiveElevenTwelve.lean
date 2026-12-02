import ProperTerminal
import StrongRankFive

/-! No connectivity hypothesis on the original eleven- or twelve-state DFA. -/
namespace RankFiveElevenTwelve
open Finset CernyTerminalSplice

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 5)
    (n : Fintype.card Q = 11 ∨ Fintype.card Q = 12) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (if Fintype.card Q = 11 then 98 else 110) := by
  classical
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  by_cases all : D = univ
  · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w = y := by
      have mem (q : Q) : q ∈ D := by simp [all]
      obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
      exact ⟨w, by simpa only [restricted_eval] using congrArg Subtype.val h⟩
    exact CernyElevenTwelve.strong_rank_five M hs reach a ha n
  · have proper : D.card < Fintype.card Q := by
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ D, all⟩)
      simpa using h
    apply CernyTerminalBudgets.proper_terminal_eleven_twelve M hs a ha n D d closed proper syncD
    intro m rank
    have card : Fintype.card D = 11 := (Fintype.card_coe D).trans m
    obtain ⟨w,hw,h⟩ := CernyElevenTwelve.strong_rank_five
      (restricted M D d closed) syncD reachD a rank.le (Or.inl card)
    exact ⟨w,hw,by simpa [card] using h⟩

#print axioms reset
end RankFiveElevenTwelve
