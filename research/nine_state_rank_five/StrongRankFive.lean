import ElevenTwelve
import FivePointReturns

/-! The eleven- and twelve-state strongly connected cases, in original letters. -/
namespace CernyElevenTwelve

theorem strong_rank_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (ha : (Finset.univ.image (fun q => M.step q a)).card≤5)
    (n : Fintype.card Q=11 ∨ Fintype.card Q=12) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(if Fintype.card Q=11 then 98 else 110) := by
  apply strong_eleven_twelve_le M hs reach a ha n
  apply weighted_of_boolean
  intro e A cross raw z s action singular
  exact FiveFamilyCover.transitive_five_returns M e A cross 5 raw z s action singular

theorem strong_rank_five_square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (ha : (Finset.univ.image (fun q => M.step q a)).card≤5)
    (n : Fintype.card Q=11 ∨ Fintype.card Q=12) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,hl⟩ := strong_rank_five M hs reach a ha n
  refine ⟨w,hw,hl.trans ?_⟩
  rcases n with h|h <;> norm_num [h]

#print axioms strong_rank_five
#print axioms strong_rank_five_square
end CernyElevenTwelve
