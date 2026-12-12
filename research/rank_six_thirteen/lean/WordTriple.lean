import EarlyGraph

namespace LongReturns.LowWord
open EarlyThirteen
open Finset ChromaticFive
variable {α Q : Type*} [Fintype Q]
/-- In the presence of an isolated label, a hard triple must contain it once.
A single affine constraint replaces the three-way coloring. -/
theorem triple (M : DFA α Q) (hs : M.IsSynchronizing) (n : 3≤Fintype.card Q) (B : ℕ) (a : List α)
    (e : Fin 6 → Q) (c : Q → Fin 6) (ei : Function.Injective e)
    (entry : ∀ q,M.evalFrom q a=e (c q)) (four : PairIn M 4 B) : PairIn M 3 (B+a.length+(Fintype.card Q-1)) := by
  classical
  by_cases alive : ∀ x : Fin 6,∃ y : Fin 6,x≠y ∧ Cheap M B (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three := ChromaticFourTail.step M hs (k:=3) (by decide) e a c entry p _ hp
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := three t ti
    exact ⟨i,j,ne,w,by omega,h⟩
  push Not at alive
  obtain ⟨x,no⟩ := alive
  let f (q : Q) : ℚ := if c q=x then 2 else -1
  intro t _
  obtain ⟨w,wl,bad⟩ := breakCount M hs f t (by intro q;unfold f;split <;> norm_num)
  let r (i : Fin 3) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin 3) (ne : i≠j) (ed : Cheap M B (e (r i)) (e (r j))) : False := by
    obtain ⟨z,zl,eq⟩ := ed
    apply fail
    refine ⟨i,j,ne,(w++a)++z,by simp;omega,?_⟩
    simp [DFA.evalFrom_of_append,entry];exact eq
  have inj : Function.Injective r := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  by_cases someX : ∃ i,r i=x
  · obtain ⟨i,hi⟩ := someX
    have form (j : Fin 3) : f (M.evalFrom (t j) w) = if j=i then 2 else -1 := by
      change (if r j=x then (2:ℚ) else -1)=_
      simp only [←hi,inj.eq_iff]
    apply bad
    simp only [form]
    exact (by decide +kernel : ∀ i : Fin 3,(∑ j : Fin 3, if j=i then (2:ℚ) else -1)=0) i
  push Not at someX
  let g : Fin 4 → Fin 6 := Fin.cases (motive:=fun _ : Fin 4 => Fin 6) x r
  have gi : Function.Injective g := by
    intro i j
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ l => exact fun h => (someX l h.symm).elim
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h => (someX k h).elim
      | succ l => exact fun h => congrArg Fin.succ (inj h)
  obtain ⟨i,j,ne,ed⟩ := four (e ∘ g) (ei.comp gi)
  have none (i j : Fin 4) (ij : i≠j) (p : Cheap M B (e (g i)) (e (g j))) : False := by
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h _ => h rfl
      | succ l => exact fun _ h => no (r l) (someX l).symm h
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ h => no (r k) (someX k).symm h.symm
      | succ l => exact fun h => hard k l (fun eq => h (congrArg Fin.succ eq))
  exact none i j ne ed


end LongReturns.LowWord

namespace LongReturns.LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩


theorem costSix (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤7*t.length+5*b.length+11*Fintype.card Q-32 := by
  obtain ⟨e,ei,c,entry⟩ := label M b 6 ge rank
  obtain ⟨five,four,_⟩ := FiveWindow.SixPrice.costs M hs ge b rank t r5
  have three := triple M hs (by omega) _ b e c ei entry four
  obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
  have r4 : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) (t++u) r4 _ _ four three
  rw [List.length_append] at wl
  exact ⟨w,hw,by omega⟩

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤19*b.length+18*Fintype.card Q-67 := by
  have entry : ∃ t : List α,(univ.image (fun q => M.evalFrom q t)).card≤5 ∧
      t.length≤2*b.length+Fintype.card Q-5 := by
    by_cases small : (univ.image (fun q => M.evalFrom q b)).card≤5
    · exact ⟨b,small,by omega⟩
    obtain ⟨t,tr,tl⟩ := pin_image_compression M hs b (by omega)
    exact ⟨t,by omega,by omega⟩
  obtain ⟨t,tr,tl⟩ := entry
  obtain ⟨w,hw,wl⟩ := costSix M hs ge b rank t tr
  exact ⟨w,hw,by omega⟩

#print axioms six
end LongReturns.LowWord
