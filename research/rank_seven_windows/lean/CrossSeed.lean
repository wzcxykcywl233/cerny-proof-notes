import CrossTail
/-! Find one cheap edge across the cut by testing its two endpoints
against the reverse return action. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G : Type*}

theorem primeEscape [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (P : I → Prop) (split : ∃ i j,P i ∧ ¬P j) (x y : I) (ne : x ≠ y) :
    ∃ w : List G,w.length ≤ Fintype.card I-2 ∧ ¬ (P (D.evalFrom x w) ↔ P (D.evalFrom y w)) := by
  by_contra! same
  let f (i : I) (w : List G) := P (D.evalFrom i w)
  obtain ⟨i,j,pi,pj⟩ := split
  have inj : Function.Injective f := by
    apply primeAction D prime perm full f ⟨i,j,fun h => pj ((congrFun h []).mp pi)⟩
    intro u v h g
    funext w
    exact congrFun h (g::w)
  exact ne (inj (funext fun w => propext (shortTest D P ⟨i,j,pi,pj⟩ x y same w)))

theorem reversedEscape [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (P : I → Prop) (split : ∃ i j,P i ∧ ¬P j) (x y : I) (ne : x ≠ y) :
    ∃ u v : I, ¬ (P u ↔ P v) ∧ ∃ w : List G,w.length ≤ Fintype.card I-2 ∧
      D.evalFrom u w=x ∧ D.evalFrom v w=y := by
  classical
  let g (a : G) := Equiv.ofBijective (fun i => D.step i a)
    ⟨perm a,Finite.surjective_of_injective (perm a)⟩
  let R : DFA G I := ⟨fun i a => (g a).symm i,D.start,Set.univ⟩
  have rev (w : List G) (i : I) : R.evalFrom (D.evalFrom i w) w.reverse=i := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      rw [List.reverse_cons,DFA.evalFrom_cons,DFA.evalFrom_of_append,ih]
      exact (g a).symm_apply_apply i
  have fwd (w : List G) (i : I) : D.evalFrom (R.evalFrom i w) w.reverse=i := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      rw [List.reverse_cons,DFA.evalFrom_cons,DFA.evalFrom_of_append,ih]
      exact (g a).apply_symm_apply i
  have all (i j : I) : ∃ w : List G,R.evalFrom i w=j := by
    obtain ⟨w,rfl⟩ := full j i
    exact ⟨w.reverse,rev w j⟩
  obtain ⟨w,wl,h⟩ := primeEscape R prime (fun a => (g a).symm.injective) all P split x y ne
  exact ⟨_,_,h,w.reverse,by simpa using wl,fwd w x,fwd w y⟩

theorem pullEdge (M : DFA α Q) (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ) (w : List (Letter α k)) (B : ℕ)
    (i j : I) (ed : Cheap M B (e ((action M e c k).evalFrom i w))
      (e ((action M e c k).evalFrom j w))) :
    Cheap M (B+w.length*(k+1)) (e i) (e j) := by
  induction w generalizing i j with
  | nil => simpa using ed
  | cons u w ih =>
    obtain ⟨v,vl,eff⟩ := ih _ _ (show Cheap M B
      (e ((action M e c k).evalFrom ((action M e c k).step i u) w))
      (e ((action M e c k).evalFrom ((action M e c k).step j u) w)) from ed)
    have ul := u.property
    refine ⟨u.val++a::v,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simpa only [action,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] using eff

theorem crossSeed [Fintype I] [DecidableEq I] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (i j : I) (ne : i ≠ j) (ed : Cheap M B (e i) (e j)) :
    ∃ x ∈ U,∃ y ∈ Uᶜ,Cheap M (B+(Fintype.card I-2)*(k+1)) (e x) (e y) := by
  obtain ⟨p,hp⟩ := pos
  obtain ⟨q,hq⟩ := neg
  obtain ⟨u,v,diff,w,wl,ux,vy⟩ := reversedEscape (action M e c k) prime
    (fun a => perm a.val a.property) full (fun i => i∈U) ⟨p,q,hp,mem_compl.mp hq⟩ i j ne
  have hit : Cheap M (B+(Fintype.card I-2)*(k+1)) (e u) (e v) := by
    obtain ⟨z,zl,ze⟩ := pullEdge M a e c entry k w B u v (by rw [ux,vy];exact ed)
    exact ⟨z,zl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _),ze⟩
  by_cases h : u∈U
  · exact ⟨u,h,v,mem_compl.mpr (fun t => diff (iff_of_true h t)),hit⟩
  · exact ⟨v,by by_contra miss; exact diff (iff_of_false h miss),u,mem_compl.mpr h,Cheap.symm hit⟩

#print axioms primeEscape
#print axioms reversedEscape
#print axioms crossSeed
end LongReturns.OrbitWindow
