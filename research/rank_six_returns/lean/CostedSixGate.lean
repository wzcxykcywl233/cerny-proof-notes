import WeightedHoleEscape

/-! Apply the hole routes to two successive compressions on a six-point image,
charging for every generator and singular gate in original input letters. -/
namespace CostedSixGate
open Finset MulAction SixReturnMotion WeightedBallGrowth

theorem shorten {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (b c : ℕ) (two : Growth (action A) p b 2) (three : Growth (action A) p c 3)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card=5 ∨ R.card=4) :
    ∃ (t : List α) (T : Finset I), t.length≤(if R.card=5 then b else c+b)+h.length ∧
      T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
  classical
  let F : Finset I := {x,y}
  have ff : F.card=2 := card_pair xy
  obtain ⟨v,vl,safe⟩ : ∃ v : List A, cost p v≤(if R.card=5 then b else c+b) ∧
      Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
    rcases size with five|four
    · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
      obtain ⟨i,eq⟩ := card_eq_one.mp one
      obtain ⟨v,vl,out⟩ : ∃ v : List A,cost p v≤b ∧ (action A).evalFrom i v∉F := by
        by_contra! all
        have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at ff;omega
        have growth := two {i} F (by simp) proper (by
          intro x hx w wl;have hxi : x=i := by simpa using hx
          exact hxi ▸ all w wl)
        rw [card_singleton,ff] at growth;omega
      exact ⟨v,by simpa [five] using vl,by simpa [eq] using out⟩
    · have twoCard : Rᶜ.card=2 := by rw [card_compl,four];rfl
      obtain ⟨v,vl,safe⟩ := WeightedHoleEscape.moves p b c two three Rᶜ F twoCard ff
      exact ⟨v,by simpa [four] using vl,safe⟩
  obtain ⟨perm,hp⟩ := eval_perm A v
  obtain ⟨u,ul,act⟩ := raw v
  let V := R.image perm
  have covers (i : I) (hi : i∈F) : i∈V := by
    apply mem_image.mpr
    refine ⟨perm.symm i,?_,perm.apply_symm_apply _⟩
    by_contra out
    exact disjoint_left.mp safe (mem_image.mpr ⟨perm.symm i,mem_compl.mpr out,by rw [hp,perm.apply_symm_apply]⟩) hi
  have loss : (V.image s).card<V.card := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    have inj := injOn_of_card_image_eq eq
    exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
  have rv : V.card=R.card := card_image_of_injective _ perm.injective
  refine ⟨u++h,V.image s,?_,by omega,?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add_right (ul.trans vl) _
  · intro i hi
    refine ⟨s (perm i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
    rw [DFA.evalFrom_of_append,act,hp,gate]

#print axioms shorten
end CostedSixGate
