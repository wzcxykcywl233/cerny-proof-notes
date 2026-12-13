import StrictHall
import ScalarStep

/-! A transversal consisting of a single label or a cheap pair.
There is one nonzero count test, including at transient states. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem upper (M : DFA α Q) (k B : ℕ) (price : PairIn M (k+1) B)
    (X : Finset Q) (h : Independent (Cheap M B) X) : X.card≤k := by
  by_contra! big
  obtain ⟨Y,sy,yc⟩:=exists_subset_card_eq (show k+1≤X.card by omega)
  let idx : Fin (k+1) ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,yc])).symm
  obtain ⟨i,j,ne,e⟩:=price (fun i => (idx i).val)
    (fun _ _ eq => idx.injective (Subtype.ext eq))
  exact h _ (sy (idx i).property) _ (sy (idx j).property)
    (fun eq => ne (idx.injective (Subtype.ext eq))) e

theorem testEdge (M : DFA α Q) (hs : M.IsSynchronizing)
    (k B : ℕ) (lo : 2≤k) (b : List α)
    (hit : ¬Miss (Cheap M B) k (univ.image (fun q => M.evalFrom q b))) :
    PairIn M k (B+b.length+(Fintype.card Q-1)) := by
  classical
  unfold Miss at hit
  push Not at hit
  obtain ⟨x,_,y,_,xy,meet⟩:=hit
  let H (p : Q) := p=x ∨ p=y
  have same (p q : Q) (hp : H p) (hq : H q) : Cheap M B p q := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact xy
    · exact xy.symm
    · exact Cheap.refl _ _ _
  let f (q : Q) : ℚ := (if H (M.evalFrom q b) then (k:ℚ) else 0)-1
  have nz (q : Q) : f q≠0 := by
    have h : (2:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  intro t _
  obtain ⟨w,wl,bad⟩:=breakCount k (by omega) M hs f t nz
  let g (i : Fin k) := M.evalFrom (M.evalFrom (t i) w) b
  by_contra fail
  have hard (i j : Fin k) (ne : i≠j) : ¬Cheap M B (g i) (g j) := by
    rintro ⟨z,zl,eq⟩
    apply fail
    refine ⟨i,j,ne,w++b++z,by simp only [List.length_append];omega,?_⟩
    simp only [DFA.evalFrom_of_append]
    exact eq
  have inj : Function.Injective g := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  let X:=univ.image g
  have sub : X⊆univ.image (fun q => M.evalFrom q b) := by
    intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ _)
  have xc : X.card=k:=by simp [X,card_image_of_injective _ inj]
  have ind : Independent (Cheap M B) X := by
    intro r hr s hs' h
    obtain ⟨i,_,rfl⟩:=mem_image.mp hr
    obtain ⟨j,_,rfl⟩:=mem_image.mp hs'
    exact hard i j (fun e => h (congrArg g e))
  obtain ⟨i,hi⟩ : ∃ i,H (g i) := by
    by_contra! nothit
    have nx : x∉X:=by
      intro h
      obtain ⟨i,_,eq⟩:=mem_image.mp h
      exact nothit i (.inl eq)
    obtain ⟨j,_,eq⟩:=mem_image.mp (meet X sub xc ind nx)
    exact nothit j (.inr eq)
  have form (j : Fin k) : f (M.evalFrom (t j) w) = (if j=i then (k:ℚ) else 0)-1 := by
    change (if H (g j) then (k:ℚ) else 0)-1=_
    have h : H (g j) ↔ j=i := by
      refine ⟨fun yes => ?_,fun e => e.symm ▸ hi⟩
      by_contra ne
      exact hard j i ne (same _ _ yes hi)
    simp only [h]
  apply bad
  simp [form,Finset.sum_sub_distrib]

#print axioms upper
#print axioms testEdge
end LongReturns.Seven56
