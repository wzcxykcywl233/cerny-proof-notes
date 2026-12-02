import RankSixBalance
import ProperTerminal

/-! A proper terminal component of a 25-state table has at most 24 states.
The coarse six-letter-rank estimate and the capture cost already total 560. -/
namespace SixTerminal25
open Finset CernyTerminalSplice

theorem proper {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=25) (D : Finset Q) (d : D) (closed : ∀ x∈D,∀ z,M.step x z∈D)
    (lt : D.card<Fintype.card Q) (syncD : (restricted M D d closed).IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤560 := by
  classical
  let R := restricted M D d closed
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ univ.image (fun q => M.step q a) := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have rankD : U.card≤6 := by
    have le := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at le
    omega
  have size : Fintype.card D=D.card := Fintype.card_coe _
  have get : ∃ s : List α, R.IsSynchronizingWord s ∧ 1+6*(25-D.card)+s.length≤560 := by
    by_cases low : 6≤Fintype.card D
    · obtain ⟨s,hw,len⟩ := RankSixBalance.coarse R syncD low a rankD
      have up : (Fintype.card D).choose 2≤(24:ℕ).choose 2 := Nat.choose_le_choose _ (by omega)
      rw [size] at len up
      norm_num [Nat.choose] at up
      exact ⟨s,hw,by omega⟩
    · obtain ⟨s,hw,len⟩ := CernyTerminalBudgets.small_power R syncD
      have up : 2^(Fintype.card D)≤32 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
      exact ⟨s,hw,by omega⟩
  obtain ⟨s,hw,sz⟩ := get
  obtain ⟨v,_,_,ret,b⟩ := splice_restricted M D d closed hs [a] 6 rank s hw
  exact ⟨[a]++v++s,ret,by simpa only [n,List.length_singleton] using b.trans (by simpa only [n,List.length_singleton] using sz)⟩

#print axioms proper
end SixTerminal25
