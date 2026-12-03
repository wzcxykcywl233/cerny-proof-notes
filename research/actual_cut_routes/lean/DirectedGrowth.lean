import DirectedPlateau

/-! Positive generator words of length at most 2r-2 already form a
strongly connected directed orbit graph whenever the full orbit is strong. -/
namespace DirectedGrowth
open DirectedComponents DirectedPlateau SaturatedSeparation
variable {I A : Type*} [Fintype I] [DecidableEq I]

theorem grow (g : A → I → I) (E : I → I → Prop) {n m : ℕ} (nm : n≤ m) :
    Extends (bounded g E n) (bounded g E m) := by
  apply Relation.ReflTransGen.mono
  intro x y close;obtain ⟨i,j,h,w,wl,ix,jy⟩:=close
  exact ⟨i,j,h,w,wl.trans nm,ix,jy⟩

theorem move (g : A → I → I) (E : I → I → Prop) (n : ℕ) (a : A) :
    ∀ x y,(bounded g E n).path x y → (bounded g E (n+1)).path (g a x) (g a y) := by
  apply Relation.ReflTransGen.lift (g a)
  intro x y e;obtain ⟨i,j,h,w,wl,rfl,rfl⟩:=e
  exact ⟨i,j,h,w++[a],by simp;omega,by simp only [append,walk],by simp only [append,walk]⟩

theorem full (g : A → I → I) (E : I → I → Prop) (inj : ∀ a,Function.Injective (g a))
    (connected : Strong (anywhere g E)) : Strong (bounded g E (2*Fintype.card I-2)) := by
  classical
  intro x y
  letI : Nonempty I:=⟨x⟩
  let limit:=2*Fintype.card I-2
  let P (n : ℕ):=bounded g E n
  let sum (n : ℕ):=count (P n)+last (P n)
  by_contra fail
  have notDone (i : ℕ) (il : i≤ limit) : ¬Strong (P i) := fun all => fail (grow g E il x y (all x y))
  have lowerEach (i : ℕ) (il : i≤ limit) : sum (i+1)<sum i := by
    have inc:=grow g E (Nat.le_succ i)
    have c:=reduce (P i) (P (i+1)) inc;have l:=fewer (P i) (P (i+1)) inc
    by_contra! same
    change count (P i)+last (P i)≤ count (P (i+1))+last (P (i+1)) at same
    have equal : count (P i)=count (P (i+1)) := by omega
    have sinks : last (P i)=last (P (i+1)) := by omega
    apply notDone i il
    apply sameStep g E (P i) (P (i+1)) inc _ (move g E i) inj equal sinks connected
    intro a b edge
    exact Relation.ReflTransGen.single ⟨a,b,edge,[],by simp,rfl,rfl⟩
  have countSteps (j : ℕ) (jl : j≤ limit+1) : sum j+j≤ sum 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev:=ih (by omega);have fee:=lowerEach j (by omega)
      change sum (j+1)+(j+1)≤ sum 0;omega
  have hi:=upper (P 0)
  have lo:=lower (P (limit+1))
  have cnt:=countSteps (limit+1) le_rfl
  change sum 0≤2*Fintype.card I at hi
  change 2≤ sum (limit+1) at lo
  dsimp only [limit] at cnt lo;omega

theorem cut (g : A → I → I) (E : I → I → Prop) (inj : ∀ a,Function.Injective (g a))
    (connected : Strong (anywhere g E)) (S : Finset I) (non : S.Nonempty) (proper : S≠Finset.univ) :
    ∃ i j,E i j ∧ ∃ w : List A,w.length≤2*Fintype.card I-2 ∧ walk g i w∉S ∧ walk g j w∈S := by
  classical
  obtain ⟨y,hy⟩:=non
  obtain ⟨x,hx⟩ : ∃ x : I,x∉S := by by_contra! all;exact proper (Finset.eq_univ_iff_forall.mpr all)
  by_contra denied
  have stay (a b : I) (e : edges g E (fun w => w.length≤2*Fintype.card I-2) a b) (out : a∉S) : b∉S := by
    intro inside;obtain ⟨i,j,h,w,wl,rfl,rfl⟩:=e;exact denied ⟨i,j,h,w,wl,out,inside⟩
  exact (propagate _ (fun z => z∉S) stay (full g E inj connected x y) hx) hy

#print axioms full
#print axioms cut
end DirectedGrowth
