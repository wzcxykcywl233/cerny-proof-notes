import HalfRank
import NextRank
import MatchCore

/-! Join the even-rank endpoint to the same route. The last result
describes what remains sufficient for the higher-rank sibling goal. -/
namespace LongReturns.LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem priced (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (i : ℕ) (size : 2≤r-i) (hi : 2*i≤r) :
    PairIn M (r-i) ((i+1)*(b.length+(Fintype.card Q-r))+i*i+(if i=0 then 1 else 2)) := by
  have rn : r≤Fintype.card Q := rank ▸ by simpa using
    (card_image_le (s:=univ) (f:=fun q => M.evalFrom q b))
  induction i with
  | zero =>
    have p := upperPair M hs b r rank (by omega) 0 (by omega)
    simpa only [Nat.sub_zero,Nat.add_zero,Nat.zero_mul,if_true] using p
  | succ i ih =>
    have p := ih (by omega) (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at p
    have q := matched M hs b (r-(i+1)) r size (by omega) (by omega) rank _ p
    have fee : Fintype.card Q-min (r-(i+1)-1) (2*(r-(i+1))+1-r) =
        Fintype.card Q-r+(if i=0 then 2 else 2*i+1) := by
      by_cases z : i=0
      · rw [if_pos z,min_eq_left (by omega)]
        omega
      · rw [if_neg z,min_eq_right (by omega)]
        omega
    rw [fee] at q
    convert q using 1
    rw [if_neg (Nat.succ_ne_zero i)]
    by_cases z : i=0
    · subst i
      simp only [if_true]
      ring
    · simp only [if_neg z]
      ring

theorem belowHalf (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (T : Finset Q) (size : T.card≤r) (j : ℕ) (lt : j<r) (hi : j≤r/2+1) :
    ∃ u : List α,(T.image (fun q => M.evalFrom q u)).card≤r-j ∧
      6*u.length+(if j=0 then 0 else 6) ≤
        3*j*(j+1)*(b.length+(Fintype.card Q-r)) + j*(j-1)*(2*j-1) + 12*j := by
  induction j with
  | zero => exact ⟨[],by simpa using size,by simp⟩
  | succ j ih =>
    obtain ⟨v,small,vl⟩:=ih (by omega) (by omega)
    have p:=priced M hs b r rank j (by omega) (by omega)
    obtain ⟨u,ul,ur⟩:=drop M _ _ p _ small
    refine ⟨v++u,?_,?_⟩
    · simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append,Nat.sub_sub] using ur
    · let B:=b.length+(Fintype.card Q-r)
      have toll : 3*j*(j+1)*B+j*(j-1)*(2*j-1)+12*j+6*((j+1)*B+j*j+2)=
          3*(j+1)*(j+1+1)*B+(j+1)*(j+1-1)*(2*(j+1)-1)+12*(j+1) := by
        cases j with
        | zero => simp;ring
        | succ i =>
          rw [show 2*(i+1)-1=2*i+1 by omega,show 2*(i+1+1)-1=2*i+3 by omega,
            Nat.succ_sub_one,Nat.succ_sub_one]
          ring
      unfold B at toll
      rw [List.length_append]
      split_ifs at * <;> omega


/-- Including thresholds for independent words in the residual hypothesis
does not require the words to be prefixes of the same synchronizing word. -/
def High : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    13 ≤ Fintype.card Q → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,2 * (Fintype.card Q)^2 + 9 * p.length ≤ 3 * (Fintype.card Q - 1)^2 →
      ¬ ∃ x y z : Q, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a, 7≤(univ.image (fun q => M.step q a)).card) →
    (28≤Fintype.card Q → ∀ a, 8≤(univ.image (fun q => M.step q a)).card) →
    (42≤Fintype.card Q → ∀ a, 9≤(univ.image (fun q => M.step q a)).card) →
    (∀ v : List α,12*v.length+11*Fintype.card Q-34 ≤ (Fintype.card Q-1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α,19*v.length+18*Fintype.card Q-67 ≤ (Fintype.card Q-1)^2 →
      7 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α,30*v.length+29*Fintype.card Q-122 ≤ (Fintype.card Q-1)^2 →
      8 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α,45*v.length+44*Fintype.card Q-215 ≤ (Fintype.card Q-1)^2 →
      9 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

theorem sibling (h : High) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro α Q inst dec M n hs reach pairs low three _ _ five
  by_contra slow
  obtain ⟨a,b,c⟩:=remaining M hs n slow
  apply slow
  refine h M n hs reach pairs low three a b c five ?_ ?_ ?_
  · intro v vl
    by_contra! rank
    obtain ⟨w,hw,wl⟩:=six M hs (by omega) v (by omega)
    exact slow ⟨w,hw,wl.trans vl⟩
  · intro v vl
    by_contra! rank
    obtain ⟨w,hw,wl⟩:=seven M hs (by omega) v (by omega)
    exact slow ⟨w,hw,wl.trans vl⟩
  · intro v vl
    by_contra! rank
    obtain ⟨w,hw,wl⟩:=eight M hs (by omega) v (by omega)
    exact slow ⟨w,hw,wl.trans vl⟩

theorem residual (h : High) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1.H2 :=
  OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.main
    RankSixFromThirteen.parent (sibling h)

#print axioms priced
#print axioms belowHalf
#print axioms sibling
#print axioms residual
end LongReturns.LowWord
