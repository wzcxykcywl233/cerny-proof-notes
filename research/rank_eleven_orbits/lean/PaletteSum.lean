import ElevenPalette
import OddSum

/-! Summation over the upper odd sizes. The graph premise is explicit.
The collision fees paid by the actual route remain separate. -/
namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem upperPaint (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (r p h : ℕ) (ph : p≤h) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤r)
    (graph : ∀ i,p≤ i → i < h → Cover (2*i+3) r)
    (B : ℕ→ℕ) (price : ∀ i,i <p → PairIn M (2*i+3) (B (2*i+3))) :
    ∃ L : ℕ, Paint M id (2*h+2) L ∧
      L+(h-p)*(h+p+1)=oddFee B p+(h-p)*(u.length+Fintype.card Q) := by
  induction h,ph using Nat.le_induction with
  | base => exact ⟨_,paintOdd M B p price,by simp⟩
  | succ h ph ih =>
    obtain ⟨L,cost,fee⟩:=ih (by omega) (fun i pi hi => graph i pi (by omega))
    have next:=step M hs u (2*h+3) r (by omega) (by omega) size (graph h ph (by omega)) L cost
    refine ⟨_,next,?_⟩
    have diff : Fintype.card Q-(2*h+3-1)+(2*h+2)=Fintype.card Q:=by omega
    have ar : (h+1-p)*(h+1+p+1)=(h-p)*(h+p+1)+(2*h+2) := by
      rw [show h+1-p=h-p+1 by omega]
      have hp : h-p+p=h := by omega
      nlinarith
    rw [ar,show h+1-p=h-p+1 by omega,add_mul,one_mul]
    omega

theorem route (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (p h : ℕ) (ph : p≤h) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (graph : ∀ i,p≤ i → i < h → Cover (2*i+3) (2*h+2))
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  obtain ⟨L,paint,fee⟩:=upperPaint M hs u _ p h ph ge size graph B (fun i hi => price _ (by omega) (by omega))
  have last:=AffinePrices.payRank M hs u _ L ge size paint
  obtain ⟨v,vl,hv⟩:=OddCycle.reduce M B (2*h) price _ size
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ last _ hv
  refine ⟨u++v++t,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),?_⟩
  simp only [List.length_append]
  omega

/-- The graph premise follows on paper from Corollary 5 of
Beaudou, Foucaud and Naserasr. It is kept explicit in Lean. -/
def ShortOddCover : Prop :=
  ∀ g r : ℕ,3≤g → g%2=1 → r+3≤2*g → Cover g r

theorem topHalf (graph : ShortOddCover) (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (h : ℕ) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    let p:=(h+1)/2
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  exact route M hs u ((h+1)/2) h (by omega) ge size
    (fun i pi _ => graph (2*i+3) (2*h+2) (by omega) (by omega) (by omega)) B price

theorem boundaryOfCover (graph : ShortOddCover) : Boundary :=
  ⟨graph 7 11 (by decide) (by decide) (by decide),graph 9 11 (by decide) (by decide) (by decide)⟩

#print axioms topHalf
#print axioms boundaryOfCover
#print axioms upperPaint
#print axioms route
end LongReturns.Palette55

