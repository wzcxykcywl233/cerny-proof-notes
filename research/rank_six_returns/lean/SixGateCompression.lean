import TwoHoleEscape

/-! Apply the hole routes to two successive compressions on a six-point image,
charging for every generator and singular gate in original input letters. -/
namespace SixGateCompression
open Finset MulAction SixReturnMotion

theorem shorten {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (P : ℕ) (raw : ∀ w : List A, ∃ t : List α, t.length≤P*w.length ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card=5 ∨ R.card=4) :
    ∃ (t : List α) (T : Finset I), t.length≤(if R.card=5 then 2 else 5)*P+h.length ∧
      T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
  classical
  let F : Finset I := {x,y}
  have ff : F.card=2 := card_pair xy
  obtain ⟨v,vl,safe⟩ : ∃ v : List A, v.length≤(if R.card=5 then 2 else 5) ∧
      Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
    rcases size with five|four
    · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
      obtain ⟨i,eq⟩ := card_eq_one.mp one
      obtain ⟨j,jnot⟩ : ∃ j, j∉F := by
        by_contra! all;rw [eq_univ_of_forall all,card_univ,Fintype.card_fin] at ff;omega
      obtain ⟨w,hw⟩ := reach i j
      obtain ⟨v,out,vl⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_exit
        (action A) i F ⟨w,hw ▸ jnot⟩
      exact ⟨v,by simpa [five,ff] using vl,by simpa [eq] using out⟩
    · have two : Rᶜ.card=2 := by rw [card_compl,four];rfl
      obtain ⟨v,vl,safe⟩ := TwoHoleEscape.moves reach Rᶜ F two ff
      exact ⟨v,by simpa [four] using vl,safe⟩
  obtain ⟨p,hp⟩ := eval_perm A v
  obtain ⟨u,ul,act⟩ := raw v
  let V := R.image p
  have covers (i : I) (hi : i∈F) : i∈V := by
    apply mem_image.mpr
    refine ⟨p.symm i,?_,p.apply_symm_apply _⟩
    by_contra out
    exact disjoint_left.mp safe (mem_image.mpr ⟨p.symm i,mem_compl.mpr out,by rw [hp,p.apply_symm_apply]⟩) hi
  have loss : (V.image s).card<V.card := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    have inj := injOn_of_card_image_eq eq
    exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
  have rv : V.card=R.card := card_image_of_injective _ p.injective
  refine ⟨u++h,V.image s,?_,by omega,?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add_right (ul.trans ((Nat.mul_le_mul_left P vl).trans_eq (Nat.mul_comm _ _))) _
  · intro i hi
    refine ⟨s (p i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
    rw [DFA.evalFrom_of_append,act,hp,gate]

#print axioms shorten
end SixGateCompression
