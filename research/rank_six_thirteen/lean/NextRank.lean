import Equator
import RankSixFromThirteen

/-! Use the half-rank theorem at rank four. The new rank
exclusions apply also when transient states are present. -/
namespace LongReturns.LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤45*b.length+44*Fintype.card Q-215 := by
  classical
  by_cases small : (univ.image (fun q => M.evalFrom q b)).card≤7
  · obtain ⟨w,hw,wl⟩ := seven M hs (by omega) b small
    exact ⟨w,hw,by omega⟩
  have r8 : (univ.image (fun q => M.evalFrom q b)).card=8 := by omega
  obtain ⟨s,sr,sl⟩ := pin_image_compression M hs b (by omega)
  by_cases low : (univ.image (fun q => M.evalFrom q s)).card≤6
  · obtain ⟨w,hw,wl⟩ := six M hs (by omega) s low
    exact ⟨w,hw,by omega⟩
  have r7 : (univ.image (fun q => M.evalFrom q s)).card=7 := by omega
  obtain ⟨f,_,d,ent⟩:=label M s 7 (by omega) r7.le
  have p7 := ChromaticFourTail.step M hs (k:=7) (by decide) f s d ent id 0
    (fun i j h => by change i=j at h;subst j;exact Cheap.refl _ _ _)
  have p6 := majority M hs b 8 r8 6 (by decide) (by decide) (by decide) _ p7
  have p5 := majority M hs b 8 r8 5 (by decide) (by decide) (by decide) _ p6
  have p4 := half M hs b 4 (by decide) r8 _ p5
  obtain ⟨t,tl,ht⟩ := drop M 7 _ p7 _ r7.le
  have rt : (univ.image (fun q => M.evalFrom q (s++t))).card≤6 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht
  obtain ⟨e,ei,c,entry⟩:=label M (s++t) 6 (by omega) rt
  have p3 := triple M hs (by omega) _ (s++t) e c ei entry p4
  obtain ⟨u,ul,hu⟩ := drop M 6 _ p6 _ rt
  obtain ⟨v,vl,hv⟩ := drop M 5 _ p5 _ hu
  have r4 : (univ.image (fun q => M.evalFrom q (s++t++u++v))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hv
  obtain ⟨w,hw,wl⟩:=SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_append] at wl
  exact ⟨w,hw,by omega⟩

theorem eightLetter (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 42≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := eight M hs (by omega) [a] rank
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ge
  simp only [List.length_singleton,hj] at wl ⊢
  rw [show 42+j-1=j+41 by omega,show (j+41)^2=j*j+82*j+1681 by ring]
  exact ⟨w,hw,by omega⟩

theorem remaining (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (slow : ¬∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2) :
    (∀ a, 7≤(univ.image (fun q => M.step q a)).card) ∧
    (28≤Fintype.card Q → ∀ a, 8≤(univ.image (fun q => M.step q a)).card) ∧
    (42≤Fintype.card Q → ∀ a, 9≤(univ.image (fun q => M.step q a)).card) := by
  refine ⟨fun a => ?_,fun big a => ?_,fun big a => ?_⟩
  · by_contra! h;exact slow (RankSixFromThirteen.square M hs a (by omega) ge)
  · by_contra! h;exact slow (sevenLetter M hs big a (by omega))
  · by_contra! h;exact slow (eightLetter M hs big a (by omega))

#print axioms eight
#print axioms eightLetter
#print axioms remaining
end LongReturns.LowWord
