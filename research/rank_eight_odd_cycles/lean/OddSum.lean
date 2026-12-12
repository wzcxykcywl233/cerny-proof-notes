import OddCycle

/-! At rank 2h+2 the last pair can be paid for with the odd terms alone.
The reset bound includes each physical drop exactly once before the last pair. -/
namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q I : Type} [Fintype Q] [DecidableEq Q]

def oddFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (2*i+3)
def allFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (i+3)

omit [Fintype Q] in
theorem paintOdd (M : DFA α Q) (B : ℕ→ℕ) (h : ℕ)
    (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    Paint M id (2*h+2) (oddFee B h) := by
  induction h with
  | zero => simpa [oddFee] using base M id
  | succ h ih =>
    have p:=globalStep M (2*h+2) _ _ (by omega) (ih (fun i h' => price i (by omega))) (price h (by omega))
    rwa [oddFee,sum_range_succ,show 2*(h+1)+2=2*h+2+2 by omega]

omit [Fintype Q] [DecidableEq Q] in
theorem paintLocal [DecidableEq I] (M : DFA α Q) (e : I→Q) (B : ℕ→ℕ) (h : ℕ)
    (price : ∀ i,i<h → Turn M e (2*i+3) (B (2*i+3))) :
    Paint M e (2*h+2) (oddFee B h) := by
  induction h with
  | zero => simpa [oddFee] using base M e
  | succ h ih =>
    have p:=turnStep M e (2*h+2) _ _ (by omega) (ih (fun i h' => price i (by omega))) (price h (by omega))
    rwa [oddFee,sum_range_succ,show 2*(h+1)+2=2*h+2+2 by omega]

theorem finalPair (M : DFA α Q) (hs : M.IsSynchronizing) (B : ℕ→ℕ)
    (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B h+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (paintOdd M B h price))

omit [Fintype Q] in
theorem reduce (M : DFA α Q) (B : ℕ→ℕ) (j : ℕ)
    (price : ∀ i,3≤ i → i≤j+2 → PairIn M i (B i))
    (T : Finset Q) (sz : T.card≤j+2) :
    ∃ v : List α,v.length≤allFee B j ∧
      (T.image (fun q => M.evalFrom q v)).card≤2 := by
  induction j generalizing T with
  | zero => exact ⟨[],by simp [allFee],by simpa using sz⟩
  | succ j ih =>
    obtain ⟨w,wl,wh⟩:=ChromaticFive.drop M (j+3) _ (price _ (by omega) (by omega)) T sz
    obtain ⟨t,tl,th⟩:=ih (fun i il iu => price i il (by omega)) _ wh
    refine ⟨w++t,?_,?_⟩
    · unfold allFee at tl ⊢
      rw [sum_range_succ,List.length_append]
      omega
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using th

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (B : ℕ→ℕ)
    (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,3≤ i → i≤2*h+2 → PairIn M i (B i)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤2*u.length+allFee B (2*h)+oddFee B h+Fintype.card Q-1 := by
  have last:=finalPair M hs B h ge u rank (fun i il => price _ (by omega) (by omega))
  obtain ⟨v,vl,hv⟩:=reduce M B (2*h) price _ rank
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ last _ hv
  refine ⟨u++v++t,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),?_⟩
  simp only [List.length_append]
  omega

theorem savings (B : ℕ→ℕ) (h : ℕ) :
    allFee B (2*h) = oddFee B h + ∑ i ∈ range h,B (2*i+4) := by
  unfold allFee oddFee
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    rw [show 2*h+1+3=2*h+4 by omega];omega

#print axioms paintLocal
#print axioms finalPair
#print axioms reset
#print axioms savings
end LongReturns.OddCycle
