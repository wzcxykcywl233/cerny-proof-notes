import SixGateCompression

/-! Contract the image of the six-state return menu to three representatives
while charging for two singular returns and at most seven inexpensive moves. -/
namespace SixThreePrefix
open Finset MulAction SixReturnMotion

theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (P : ℕ) (raw : ∀ w : List A, ∃ t : List α, t.length≤P*w.length ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤7*P+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤5*P+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := SixGateCompression.shorten M e A reach P raw h s gate x y xy hit V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := SixGateCompression.shorten M e A reach P raw h s gate x y xy hit R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

theorem to_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q, M.step q a=e (c q))
    (k : ℕ) (full : ∀ x : I, orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤3 ∧ w.length≤7*(k+1)+3*v.length+4 := by
  classical
  let A := generator M e c k
  let s (i : I) := c (M.evalFrom (e i) v)
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by
    simpa [h,s,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have reach (i j : I) : ∃ w : List A, (action A).evalFrom i w=j := by
    obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans hg⟩
  let R := univ.image s
  have small : R.card≤5 := by
    have bound := R.card_le_univ
    by_contra! big
    have eq : R.card=(univ : Finset I).card := by simp at bound ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩ := bad
  obtain ⟨t,T,len,sz,act⟩ := compress M e A reach (k+1) (raw_word M a e c entry k) h s gate x y ne hit R small
  let w := a::(h++t)
  have sub : univ.image (fun q => M.evalFrom q w) ⊆ T.image e := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,eq⟩ := act (s (c p)) (mem_image_of_mem _ (mem_univ _))
    exact mem_image.mpr ⟨j,hj,by simpa [w,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
  refine ⟨w,(card_le_card sub).trans (card_image_le.trans sz),?_⟩
  simp only [w,h,List.length_append,List.length_cons,List.length_nil] at len ⊢
  omega

#print axioms to_three
end SixThreePrefix
