import WordTriple
import Hajnal
import ScalarStep

/-! A common part of all maximum independent sets saves one step
per label in the original transition table. The rank need not be fixed.
For the intersection inequality see Hajnal's result, e.g. Proposition 2.12
at https://web.math.princeton.edu/~nalon/PDFS/afkk2.pdf#page=8 . -/
namespace LongReturns.LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem majority (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (k : ℕ) (lo : 2≤k) (lt : k<r) (high : r<2*k)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-(2*k-r))) := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  let S := univ.image (fun q => M.evalFrom q b)
  let ix : S ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : Fin r) : Q := (ix.symm i).val
  let c (q : Q) : Fin r := ix ⟨M.evalFrom q b,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q b=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  obtain ⟨U,big,core⟩ := CommonCore.sharedSet M B k r e ei high next
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 2*k-r≤U.card by omega)
  rw [←sz]
  exact CommonCore.stepMany M hs B k r lo b e c entry onto T (card_pos.mp (by omega))
    (by omega) (fun x hx => core x (sub hx))

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤30*b.length+29*Fintype.card Q-122 := by
  classical
  by_cases small : (univ.image (fun q => M.evalFrom q b)).card≤6
  · obtain ⟨w,hw,wl⟩ := six M hs (by omega) b small
    exact ⟨w,hw,by omega⟩
  have exact7 : (univ.image (fun q => M.evalFrom q b)).card=7 := by omega
  obtain ⟨t,tr,tl⟩ := pin_image_compression M hs b (by omega)
  have r6 : (univ.image (fun q => M.evalFrom q t)).card≤6 := by omega
  obtain ⟨e,ei,c,entry⟩:=label M t 6 (by omega) r6
  have p6 := ChromaticFourTail.step M hs (k:=6) (by decide) e t c entry id 0
    (fun i j h => by change i=j at h;subst j;exact Cheap.refl _ _ _)
  have p5 := majority M hs b 7 exact7 5 (by decide) (by decide) (by decide) _ p6
  have p4 := majority M hs b 7 exact7 4 (by decide) (by decide) (by decide) _ p5
  have p3 := triple M hs (by omega) _ t e c ei entry p4
  obtain ⟨u,ul,hu⟩ := drop M 6 _ p6 _ r6
  obtain ⟨v,vl,hv⟩ := drop M 5 _ p5 _ hu
  have r4 : (univ.image (fun q => M.evalFrom q (t++u++v))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hv
  obtain ⟨w,hw,wl⟩:=SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_append] at wl
  exact ⟨w,hw,by omega⟩

theorem sevenLetter (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 28≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := seven M hs (by omega) [a] rank
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ge
  simp only [List.length_singleton,hj] at wl ⊢
  rw [show 28+j-1=j+27 by omega,show (j+27)^2=j*j+54*j+729 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms majority
#print axioms seven
#print axioms sevenLetter
end LongReturns.LowWord
