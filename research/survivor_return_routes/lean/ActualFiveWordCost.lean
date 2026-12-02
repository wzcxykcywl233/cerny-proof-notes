import RankSixBalance

/-! Pay for a rank-five word using its actual cross-fiber pair count. -/
namespace ActualFiveWordCost
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

def quick (v : List α) : Finset (Finset Q) :=
  (univ.powersetCard 2).filter (fun S => (S.image (fun x => M.evalFrom x v)).card ≤ 1)

theorem priced (hs : M.IsSynchronizing) (hn : 6 ≤ Fintype.card Q) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (9*v.length+7*Fintype.card Q-24)+((Fintype.card Q).choose 2-(quick M v).card) := by
  classical
  obtain ⟨u,hu,ul⟩ := RankSixBalance.four_of_five M hs hn v rank
  obtain ⟨w,hw,wl⟩ := pair_pool_reset M hs (by omega) u hu (quick M v) v.length
    (filter_subset _ _) (fun S h => ⟨v,le_rfl,(mem_filter.mp h).2⟩)
  exact ⟨w,hw,by omega⟩

#print axioms priced
end ActualFiveWordCost
