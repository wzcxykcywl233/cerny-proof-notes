import RankSixBalance

/-! A word of rank at most five and length at most the number of states
suffices for the square bound on every synchronizing table with n≥29.
A one-letter auxiliary table is used only to count the kernel of the word.
Every selected pair is paid for by that entire original word. -/
namespace ShortRankFiveWord
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤(Fintype.card Q).choose 2+9*v.length+3*Fintype.card Q+26 := by
  let K : DFA Unit Q := { start := M.start, accept := Set.univ, step := fun q _ => M.evalFrom q v }
  obtain ⟨P,sub,size,quick⟩ := RankSixBalance.kernel_pool K ()
  change 4*Fintype.card Q≤P.card+10*(univ.image (fun q => M.evalFrom q v)).card at size
  obtain ⟨u,hu,ul⟩ := RankSixBalance.four_of_five M hs hn v rank
  obtain ⟨w,hw,wl⟩ := pair_pool_reset M hs (by omega) u hu P v.length sub
    (fun S h => ⟨v,le_rfl,quick S h⟩)
  have cap := card_le_card sub
  rw [card_powersetCard,card_univ] at cap
  exact ⟨w,hw,by omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (short : v.length≤Fintype.card Q) (hn : 29≤Fintype.card Q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩ := bound M hs (by omega) v rank
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le hn
  rw [eq] at b short ⊢
  have s : 29+j-1=j+28 := by omega
  rw [Nat.choose_two_right,s] at b
  rw [s]
  have prod : (29+j)*(j+28)=j*j+57*j+812 := by ring
  have sq : (j+28)^2=j*j+56*j+784 := by ring
  rw [prod] at b;rw [sq]
  exact ⟨w,hw,by omega⟩

#print axioms bound
#print axioms square
end ShortRankFiveWord
