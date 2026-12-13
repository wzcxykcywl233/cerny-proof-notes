import Frontier55
import OddProjection

/-! Remove the explicit graph premise of section 55. -/
namespace LongReturns.Projected55
open Finset OddCycle Palette55 ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem shortOdd : ShortOddCover := by
  intro g r ge odd size I dec R sym U uc small
  exact OddProjection.rainbow sym ge odd U (by omega) small

theorem boundary : Palette55.Boundary := boundaryOfCover shortOdd

theorem topHalf (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (h : ℕ) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    let p:=(h+1)/2
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  exact Palette55.topHalf shortOdd M hs u h ge size B price

theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+505≤47*b.length+36*u10.length+82*Fintype.card Q := by
  exact Palette55.elevenTwo M hs boundary ge b u10 rank r10

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+865≤119*b.length+118*Fintype.card Q := by
  have p:=LowWord.Reuse.start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 11 _ p _ rank
  have red : (univ.image (fun q => M.evalFrom q (b++u))).card≤10:=by
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b (b++u) rank red
  rw [List.length_append] at wl
  exact ⟨w,hw,by omega⟩

theorem elevenFrom89 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 89≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  exact Window55.elevenFrom89 boundary M hs a rank ge

theorem reduce (h : Frontier55.RemainingAt 89) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Frontier55.reduceWithGraph boundary h

#print axioms shortOdd
#print axioms boundary
#print axioms topHalf
#print axioms elevenTwo
#print axioms eleven
#print axioms elevenFrom89
#print axioms reduce
end LongReturns.Projected55
