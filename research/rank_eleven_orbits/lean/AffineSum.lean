import BareEscape
import OddSum

/-! Choose an actual collision or an affine test independently at
each odd size. Only the second billing of a stage is replaced. -/
namespace LongReturns.TightOdd
open Finset OddCycle ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Test (M : DFA α Q) (g C : ℕ) : Prop :=
  PairIn M g C ∨ (7≤g ∧ ∃ u : List α,
    4*((univ.image (fun q => M.evalFrom q u)).card-g)<g ∧
    u.length+(Fintype.card Q-1)≤C)

theorem flexiblePaint (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (C : ℕ→ℕ) (h : ℕ) (price : ∀ i,i<h → Test M (2*i+3) (C (2*i+3))) :
    Paint M id (2*h+2) (oddFee C h) := by
  induction h with
  | zero => simpa [oddFee] using base M id
  | succ h ih =>
    have paint:=ih (fun i p => price i (by omega))
    have eq : oddFee C (h+1)=oddFee C h+C (2*h+3):=by rw [oddFee,sum_range_succ];rfl
    rw [eq,show 2*(h+1)+2=2*h+2+2 by omega]
    rcases price h (by omega) with p|⟨lo,u,size,fee⟩
    · exact globalStep M (2*h+2) _ _ (by omega) paint p
    have step:=escape M hs reach u (2*h+3) lo (by omega) size _ paint
    intro X xc
    obtain ⟨col,ok⟩:=step X xc
    exact ⟨col,fun i hi j hj same => SplitWindow.inc (ok i hi j hj same) (by omega)⟩

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (B C : ℕ→ℕ) (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,3≤ i → i≤2*h+2 → PairIn M i (B i))
    (test : ∀ i,i<h → Test M (2*i+3) (C (2*i+3))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤2*u.length+allFee B (2*h)+oddFee C h+Fintype.card Q-1 := by
  have paint:=flexiblePaint M hs reach C h test
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  have last:=pay M hs e c u entry _ (pull M e _ _ paint)
  obtain ⟨v,vl,hv⟩:=OddCycle.reduce M B (2*h) price _ rank
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ last _ hv
  refine ⟨u++v++t,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),?_⟩
  simp only [List.length_append]
  omega

def cheaper (B : ℕ→ℕ) (r n L g : ℕ) :=
  if 7≤g ∧ 4*(r-g)<g then min (B g) (L+(n-1)) else B g

theorem fromPrefix (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (B : ℕ→ℕ) (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,3≤ i → i≤2*h+2 → PairIn M i (B i)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤2*u.length+allFee B (2*h)+
        oddFee (cheaper B (2*h+2) (Fintype.card Q) u.length) h+Fintype.card Q-1 := by
  apply reset M hs reach _ _ h ge u rank price
  intro i hi
  have p:=price (2*i+3) (by omega) (by omega)
  unfold cheaper
  split
  · rename_i ok
    by_cases less : B (2*i+3)≤u.length+(Fintype.card Q-1)
    · rw [min_eq_left less];exact Or.inl p
    exact Or.inr ⟨ok.1,u,by omega,by omega⟩
  exact Or.inl p

#print axioms flexiblePaint
#print axioms reset
#print axioms fromPrefix
end LongReturns.TightOdd
