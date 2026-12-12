import FinalAll

/-!
# Arbitrary words and rank, without connectivity assumptions

A six-state word and the five-state word produced from it are both
available for the final colorings. The focus here is on small excess
rank. The coefficient remains exponential in the excess.
-/
namespace WordCost
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤21*b.length+20*Fintype.card Q-79 := by
  have entry : ∃ t : List α,(univ.image (fun q => M.evalFrom q t)).card≤5 ∧
      t.length≤2*b.length+Fintype.card Q-5 := by
    by_cases small : (univ.image (fun q => M.evalFrom q b)).card≤5
    · exact ⟨b,small,by omega⟩
    obtain ⟨t,tr,tl⟩ := pin_image_compression M hs b (by omega)
    exact ⟨t,by omega,by omega⟩
  obtain ⟨t,tr,tl⟩ := entry
  exact rankFiveShort M hs ge b rank t tr _ (Or.inl (by omega))

/-- The extra five on the right records the constant saved at rank six. -/
theorem arbitrary (M : DFA α Q) (hs : M.IsSynchronizing) (m : ℕ)
    (size : 6+m≤Fintype.card Q) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card≤6+m) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+Fintype.card Q≤21*2^m*(b.length+(Fintype.card Q-(6+m))+2)+5 := by
  induction m generalizing b with
  | zero =>
    obtain ⟨w,hw,wl⟩ := six M hs (by omega) b rank
    exact ⟨w,hw,by simp only [pow_zero,Nat.mul_one];omega⟩
  | succ m ih =>
    have next : ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card≤6+m ∧
        u.length≤2*b.length+(Fintype.card Q-(6+m)) := by
      by_cases cheap : (univ.image (fun q => M.evalFrom q b)).card≤6+m
      · exact ⟨b,cheap,by omega⟩
      obtain ⟨u,ur,ul⟩ := pin_image_compression M hs b (by omega)
      exact ⟨u,by omega,by omega⟩
    obtain ⟨u,ur,ul⟩ := next
    obtain ⟨w,hw,wl⟩ := ih (by omega) u ur
    refine ⟨w,hw,wl.trans ?_⟩
    rw [pow_succ,← Nat.mul_assoc 21, Nat.mul_assoc (21*2^m)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem linearSix (M : DFA α Q) (hs : M.IsSynchronizing) (n : 42≤Fintype.card Q)
    (b : List α) (length : b.length≤Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := six M hs (by omega) b rank
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le n
  refine ⟨w,hw,?_⟩
  rw [hj] at length wl ⊢
  rw [show 42+j-1=j+41 by omega,show (j+41)^2=j*j+82*j+1681 by ring]
  omega


theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤42*b.length+41*Fintype.card Q-205 := by
  obtain ⟨w,hw,wl⟩ := arbitrary M hs 1 ge b rank
  norm_num at wl
  exact ⟨w,hw,by omega⟩

theorem sevenLetter (M : DFA α Q) (hs : M.IsSynchronizing) (n : 39≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := seven M hs (by omega) [a] rank
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le n
  refine ⟨w,hw,?_⟩
  simp only [List.length_singleton,hj] at wl ⊢
  rw [show 39+j-1=j+38 by omega,show (j+38)^2=j*j+76*j+1444 by ring]
  omega

#print axioms seven
#print axioms sevenLetter


#print axioms six
#print axioms arbitrary
#print axioms linearSix
end WordCost

