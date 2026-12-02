import FourPhysical

/-! A linear physical cost after reaching four labels from a five-point entry. -/
namespace ChromaticFourTail
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
private theorem labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

theorem step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
    (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
    (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  classical
  intro s _
  have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
      ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
    by_cases full : Function.Surjective (p ∘ c)
    · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
    · refine ⟨[],by simp,?_⟩
      intro inj
      apply full
      intro y
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
      exact ⟨s x,by simpa using hx⟩
  obtain ⟨u,ul,bad⟩ := collision
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := easy _ _ eq
  exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
    by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : 5≤Fintype.card Q) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤12*v.length+11*Fintype.card Q-34 := by
  classical
  obtain ⟨e,ei,c,ent⟩ := labels M v 5 hn hv
  have a := step M hs (k:=5) (by decide) e v c ent id 0
    (fun i j eq => by change i=j at eq;subst j;exact Cheap.refl _ _ _)
  rw [show v.length+(Fintype.card Q-5+1)+0=v.length+Fintype.card Q-4 by omega] at a
  obtain ⟨p,_,cp⟩ := colorFour M e ei _ a
  have b := step M hs (k:=4) (by decide) e v c ent p _ cp
  rw [show v.length+(Fintype.card Q-4+1)+(v.length+Fintype.card Q-4)=2*v.length+2*Fintype.card Q-7 by omega] at b
  obtain ⟨q,_,cq⟩ := colorThree M e ei _ b
  have d := step M hs (k:=3) (by decide) e v c ent q _ cq
  rw [show v.length+(Fintype.card Q-3+1)+(2*v.length+2*Fintype.card Q-7)=3*v.length+3*Fintype.card Q-9 by omega] at d
  obtain ⟨u,ul,ru⟩ := drop M 5 _ a _ hv
  let z := v++u
  have rz : (univ.image (fun q => M.evalFrom q z)).card≤4 := by
    simpa [z,image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
  obtain ⟨f,_,g,ent4⟩ := labels M z 4 (by omega) rz
  obtain ⟨paint,easy⟩ := FourPhysical.color M d f
  have pair := step M hs (k:=2) (by decide) f z g ent4 paint _ easy
  obtain ⟨w,rw2,wl⟩ := rankTwoOfTower M hn v hv a b d
  obtain ⟨fin,fl,stop⟩ := drop M 2 _ pair _ rw2
  have zl : z.length≤2*v.length+Fintype.card Q-4 := by
    simp only [z,List.length_append];omega
  refine ⟨w++fin,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using stop),?_⟩
  simp only [List.length_append]
  omega

theorem hundred (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : Fintype.card Q=100) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
    (vl : v.length≤727) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9801 := by
  obtain ⟨w,hw,wl⟩ := reset M hs (by omega) v hv
  exact ⟨w,hw,by omega⟩

#print axioms reset
#print axioms hundred
end ChromaticFourTail
