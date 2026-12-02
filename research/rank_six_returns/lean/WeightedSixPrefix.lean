import CostedSixGate
import ThreePoolGrowth

/-! Contract the image of the six-state return menu to three representatives
while charging for two singular returns and at most seven inexpensive moves. -/
namespace WeightedSixPrefix
open Finset MulAction SixReturnMotion WeightedBallGrowth

theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (B C : ℕ) (two : Growth (action A) p B 2) (three : Growth (action A) p C 3)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤2*B+C+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤C+B+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := CostedSixGate.shorten M e A p B C two three raw h s gate x y xy hit V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := CostedSixGate.shorten M e A p B C two three raw h s gate x y xy hit R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

theorem to_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q, M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (physical : ∀ x y, ∃ w : List α,M.evalFrom x w=y) (inj : Function.Injective e)
    (n : Fintype.card Q<6+3*l)
    (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
    (full : ∀ x : I, orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤3 ∧ w.length≤3*(k+1)+4*(l+1)+3*v.length+4 := by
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
  let cheap (b : A) := b.val∈generator M e c l
  let price (b : A) := if cheap b then l+1 else k+1
  have cp (b : A) (hb : cheap b) : price b≤l+1 := by simp [price,hb]
  have fp (b : A) : price b≤k+1 := by dsimp [price];split <;> omega
  have growth := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega)
    cp fp reach (ThreePoolGrowth.no_chain M physical a e c inj entry l k lk n bij)
  have raw (u : List A) : ∃ t : List α,t.length≤cost price u ∧
      ∀ i,M.evalFrom (e i) t=e ((action A).evalFrom i u) := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b u ih =>
      have one : ∃ s : List α, s.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) s)=b.val i := by
        by_cases available : cheap b
        · have eq : price b=l+1 := by simp [price,available]
          obtain ⟨s,sl,act⟩ := available
          exact ⟨s,by omega,act⟩
        · obtain ⟨s,sl,act⟩ := b.property
          exact ⟨s,by simp [price,available];omega,act⟩
      obtain ⟨s,sl,act⟩ := one
      obtain ⟨t,tl,act'⟩ := ih
      refine ⟨(s++[a])++t,by simp only [cost_cons,List.length_append,List.length_singleton];omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) s) a) t=_
      rw [entry,act,act'];rfl
  obtain ⟨t,T,len,sz,act⟩ := compress M e A price _ _ (growth 1) (growth 2) raw h s gate x y ne hit R small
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
end WeightedSixPrefix
