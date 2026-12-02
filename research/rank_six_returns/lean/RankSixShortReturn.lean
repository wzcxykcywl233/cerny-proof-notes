import RankSixBalance

/-! A rank-five entrance of measured length can be completed using any
original-letter pair pool. The 25-state thresholds keep the three prospective
entrance depths separate. -/
namespace RankSixShortReturn
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem from_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q)
    (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (P : Finset (Finset Q)) (j : ℕ) (sub : P⊆univ.powersetCard 2)
    (merges : ∀ S∈P, ∃ t : List α, t.length≤j ∧ (S.image (fun q => M.evalFrom q t)).card≤1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤8*v.length+7*Fintype.card Q-24+((Fintype.card Q).choose 2-P.card)+j := by
  obtain ⟨u,hu,hl⟩ := RankSixBalance.four_of_five M hs hn v hv
  obtain ⟨w,hw,len⟩ := pair_pool_reset M hs (by omega) u hu P j sub merges
  exact ⟨w,hw,by omega⟩

theorem early25 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (n : Fintype.card Q=25) (a : α) (ha : (univ.image (fun q => M.step q a)).card≤6)
    (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card≤5) (hl : v.length≤20) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤572 := by
  obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a ha v hv
  rw [n] at b
  norm_num [Nat.choose] at b
  exact ⟨w,hw,by omega⟩

/-- For a return with intermediate word of length d the necessary reserve on
a physical pool is 8d−109. In particular d=19 and 20 give 43 and 51. -/
theorem pool25 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (n : Fintype.card Q=25) (d : ℕ) (v : List α) (vl : v.length≤d+2)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (P : Finset (Finset Q)) (j : ℕ) (sub : P⊆univ.powersetCard 2)
    (merges : ∀ S∈P, ∃ t : List α, t.length≤j ∧ (S.image (fun q => M.evalFrom q t)).card≤1)
    (reserve : 8*d+j≤P.card+109) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤576 := by
  obtain ⟨w,hw,b⟩ := from_pool M hs (by omega) v hv P j sub merges
  have cap := card_le_card sub
  rw [card_powersetCard,card_univ,n] at cap
  rw [n] at b
  norm_num [Nat.choose] at cap b
  exact ⟨w,hw,by omega⟩

#print axioms early25
#print axioms pool25
end RankSixShortReturn
