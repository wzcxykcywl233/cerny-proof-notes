import AdaptiveSixGate
import ThreePoolGrowth

/-! Contract the image of the six-state return menu to three representatives
while charging for two singular returns and at most seven inexpensive moves. -/
namespace AdaptiveSixPrefix
open Finset MulAction SixReturnMotion WeightedBallGrowth

theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L B C : ℕ) (two : Growth (action A) p B 2) (three : Growth (action A) p C 3)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤L+B+C+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤C+B+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := AdaptiveSixGate.shorten M e A p L B C two three single raw h s gate x y xy hit V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := AdaptiveSixGate.shorten M e A p L B C two three single raw h s gate x y xy hit R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

#print axioms compress
end AdaptiveSixPrefix
