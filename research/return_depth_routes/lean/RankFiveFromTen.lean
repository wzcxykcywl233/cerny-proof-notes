import RankFiveTen
import RankFiveElevenTwelve

/-! Exact quadratic upper bound in every dimension at least ten whenever
some original letter has rank at most five. -/
namespace RankFiveFromTen
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤5)
    (size : 10≤Fintype.card Q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases large : 13≤Fintype.card Q
  · exact rank_five_of_thirteen M hs large a rank
  by_cases ten : Fintype.card Q=10
  · obtain ⟨w,hw,hl⟩ := RankFiveTen.reset M hs a rank ten
    exact ⟨w,hw,by simpa [ten] using hl⟩
  have remaining : Fintype.card Q=11 ∨ Fintype.card Q=12 := by omega
  obtain ⟨w,hw,hl⟩ := RankFiveElevenTwelve.reset M hs a rank remaining
  refine ⟨w,hw,?_⟩
  rcases remaining with h|h <;> simp [h] at hl ⊢ <;> omega

#print axioms reset
end RankFiveFromTen
