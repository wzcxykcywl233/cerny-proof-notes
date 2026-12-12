import SmallEscape

/-! A cheap closed subset of a collapsed pair forces a useful common
core outside it. Translate away from the core before the next compression. -/
namespace LongReturns.SplitWindow
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth

theorem outside {I : Type*} [Fintype I] [DecidableEq I]
    (R : I→I→Prop) (x y : I) (xy : x≠y) (edge : R x y)
    (j : ℕ) (cap : ∀ X : Finset I,Independent R X → X.card≤j)
    (Y : Finset I) (yc : Y.card=j) (yi : Independent R Y) :
    ∃ D : Finset I, D⊆({x,y} : Finset I)ᶜ ∧ 2*j≤D.card+Fintype.card I ∧
      ∀ X : Finset I,X.card=j → Independent R X → D⊆X := by
  classical
  let F := univ.filter (fun X : Finset I => X.card=j ∧ Independent R X)
  have good (X : Finset I) (hX : X∈F) := (mem_filter.mp hX).2
  obtain ⟨C,V,core,whole,sz⟩ := hajnal R j cap F ⟨Y,mem_filter.mpr ⟨mem_univ _,yc,yi⟩⟩ good
  have common (X : Finset I) (hc : X.card=j) (ind : Independent R X) : C⊆X :=
    fun i hi => (core i).mp hi X (mem_filter.mpr ⟨mem_univ _,hc,ind⟩)
  have bound (t : I) (nt : t∉V) : V.card<Fintype.card I := by
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ V,
      fun eq => nt (eq ▸ mem_univ t)⟩)
    rwa [card_univ] at h
  have sub (i : I) (hi : i∈C) : i∈V := (whole i).mpr
    ⟨Y,mem_filter.mpr ⟨mem_univ _,yc,yi⟩,common Y yc yi hi⟩
  by_cases xc : x∈C
  · have miss : y∉V := by
      intro hy
      obtain ⟨X,hX,hy⟩ := (whole y).mp hy
      exact (good _ hX).2 _ ((core x).mp xc X hX) _ hy xy edge
    refine ⟨C.erase x,?_,?_,fun X hc ind => (erase_subset _ _).trans (common X hc ind)⟩
    · intro i hi
      obtain ⟨ne,ic⟩ := mem_erase.mp hi
      exact mem_compl.mpr (by simp [ne,show i≠y from fun eq => miss (eq ▸ sub i ic)])
    · have := bound _ miss
      rw [card_erase_of_mem xc]
      omega
  by_cases yc' : y∈C
  · have miss : x∉V := by
      intro hx
      obtain ⟨X,hX,hx⟩ := (whole x).mp hx
      exact (good _ hX).2 _ hx _ ((core y).mp yc' X hX) xy edge
    refine ⟨C.erase y,?_,?_,fun X hc ind => (erase_subset _ _).trans (common X hc ind)⟩
    · intro i hi
      obtain ⟨ne,ic⟩ := mem_erase.mp hi
      exact mem_compl.mpr (by simp [ne,show i≠x from fun eq => miss (eq ▸ sub i ic)])
    · have := bound _ miss
      rw [card_erase_of_mem yc']
      omega
  refine ⟨C,?_,sz.trans (Nat.add_le_add_left V.card_le_univ _),common⟩
  intro i hi
  exact mem_compl.mpr (by simp [show i≠x from fun eq => xc (eq ▸ hi),show i≠y from fun eq => yc' (eq ▸ hi)])

variable {α Q : Type}

theorem rise (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (j : ℕ) (more : r<2*j) (size : j+3≤r)
    (B : ℕ) (prev : Turn M e (j+1) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    Turn M e j (B+(r-j+1)*(l+1)) := by
  classical
  let R (u v : Fin r) := ∃ (t : List α) (g : Fin r→Fin r),t.length≤B ∧
    (∀ i,M.evalFrom (e i) t=e (g i)) ∧ g u=g v
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤j := by
    by_contra! fail
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show j+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,t,ht,ne,eq⟩ := prev Y sz
    exact ind _ (sub hi) _ (sub ht) ne ⟨w,f,wl,act,eq⟩
  let A := action M e c l
  have inj (b : Letter α l) : Function.Injective (fun i => A.step i b) := perm b.val b.property
  intro X xc
  obtain ⟨w,wl,move⟩ : ∃ w : List (Letter α l),w.length≤r-j+1 ∧
      ¬Independent R (X.image (fun i => A.evalFrom i w)) := by
    by_cases ind : Independent R X
    swap
    · exact ⟨[],by simp,by simpa using ind⟩
    obtain ⟨D,out,ds,common⟩ := outside R x y xy ⟨h,s,hl,gate,hit⟩ j cap X xc ind
    rw [Fintype.card_fin] at ds
    have small := (card_le_card sub).trans (card_pair xy).le
    have room : X.card<Uᶜ.card := by rw [card_compl,Fintype.card_fin];omega
    obtain ⟨w,wl,avoid⟩ := avoidBy A inj U pos st only D X
      (fun i hi => mem_compl.mpr (fun ii => mem_compl.mp (out hi) (sub ii)))
      (card_pos.mp (by omega)) room (r-j+1) (by omega)
    refine ⟨w,wl,fun ind => avoid (common _ ?_ ind)⟩
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A inj w
    simp only [hp,card_image_of_injective _ p.injective,xc]
  have costBound (w : List (Letter α l)) : cost fee w≤w.length*(l+1) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have cheap : fee b≤l+1 := Nat.add_le_add_right b.property 1
      simp only [cost_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨z,zl,act⟩ := realize M a e c entry l w
  have bound := zl.trans ((costBound w).trans (Nat.mul_le_mul_right (l+1) wl))
  unfold Independent at move
  push Not at move
  obtain ⟨u,hu,v,hv,ne,t,g,tl,ag,eq⟩ := move
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  refine ⟨z++t,fun i => g (A.evalFrom i w),by rw [List.length_append];omega,?_,
    i,hi,q,hq,fun h => ne (h ▸ rfl),eq⟩
  intro i
  rw [DFA.evalFrom_of_append,act,ag]

theorem coreLift (M : DFA α Q) (a : α) (r : ℕ) (lo : 7≤r)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (prev : Turn M e (r-2) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    Turn M e (r-3) (B+4*(l+1)) := by
  rw [show (4:ℕ)=r-(r-3)+1 by omega]
  apply rise M a r e c entry l perm U pos st only _ (by omega) (by omega) B _ h hl s gate x y xy hit sub
  rwa [show r-3+1=r-2 by omega]

#print axioms outside
#print axioms rise
#print axioms coreLift
end LongReturns.SplitWindow
