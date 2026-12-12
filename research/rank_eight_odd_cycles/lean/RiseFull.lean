import CoreLift
import Thirds

/-! Repeatedly use the intersections of maximum independent sets. The
collision price remains local on the same labelled image throughout. -/
namespace LongReturns.SplitWindow
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth
variable {α Q : Type}

theorem riseFull (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (all : Trans M e c k) (chain : Two M e c l k)
    (i : ℕ) (ilo : 0< i) (ihi : 2*i<r)
    (B : ℕ) (prev : Turn M e (r-i+1) B) :
    Turn M e (r-i) (B+(k+1)+i*(l+1)) := by
  classical
  let R (u v : Fin r) := ∃ (t : List α) (g : Fin r→Fin r),t.length≤B ∧
    (∀ q,M.evalFrom (e q) t=e (g q)) ∧ g u=g v
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤r-i := by
    by_contra! fail
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show r-i+1≤X.card by omega)
    obtain ⟨w,f,wl,act,u,hu,t,ht,ne,eq⟩ := prev Y sz
    exact ind _ (sub hu) _ (sub ht) ne ⟨w,f,wl,act,eq⟩
  let A := action M e c k
  have inj (b : Letter α k) : Function.Injective (fun q => A.step q b) := perm b.val b.property
  have expand := WeightedBallGrowth.grow A fee (fun b => b.val.length≤l) (l+1) (k+1)
    (by omega) (fun _ h => Nat.add_le_add_right h 1)
    (fun b => Nat.add_le_add_right b.property 1) all chain i
  intro X xc
  obtain ⟨w,wl,move⟩ : ∃ w : List (Letter α k),cost fee w≤k+1+i*(l+1) ∧
      ¬Independent R (X.image (fun q => A.evalFrom q w)) := by
    by_cases ind : Independent R X
    swap
    · exact ⟨[],by simp,by simpa using ind⟩
    let F := univ.filter (fun T : Finset (Fin r) => T.card=r-i ∧ Independent R T)
    have good (T : Finset (Fin r)) (hT : T∈F) := (mem_filter.mp hT).2
    obtain ⟨D,V,core,_,sz⟩ := hajnal R (r-i) cap F ⟨X,mem_filter.mpr ⟨mem_univ _,xc,ind⟩⟩ good
    have vc := V.card_le_univ
    have dc := D.card_le_univ
    rw [Fintype.card_fin] at vc dc
    have proper : Dᶜ≠univ := by
      intro eq
      have h := congrArg Finset.card eq
      rw [card_compl,card_univ,Fintype.card_fin] at h
      omega
    have pos : Xᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin];omega)
    by_contra! hard
    have contra := expand Xᶜ Dᶜ pos proper (by
      intro q hq w wl
      apply mem_compl.mpr
      intro hit
      obtain ⟨p,hp⟩ := GenericHoles.eval_perm A inj w
      have mem : X.image (fun t => A.evalFrom t w)∈F := by
        refine mem_filter.mpr ⟨mem_univ _,?_,hard w wl⟩
        simp only [hp,card_image_of_injective _ p.injective,xc]
      obtain ⟨y,hy,eq⟩ := mem_image.mp ((core _).mp hit _ mem)
      change A.evalFrom y w=A.evalFrom q w at eq
      rw [hp,hp] at eq
      exact mem_compl.mp hq (p.injective eq ▸ hy))
    rw [card_compl,card_compl,Fintype.card_fin] at contra
    omega
  obtain ⟨z,zl,act⟩ := realize M a e c entry k w
  unfold Independent at move
  push Not at move
  obtain ⟨u,hu,v,hv,ne,t,g,tl,ag,eq⟩ := move
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  refine ⟨z++t,fun j => g (A.evalFrom j w),by rw [List.length_append];omega,?_,
    q,hq,s,hs,fun h => ne (h ▸ rfl),eq⟩
  intro j
  rw [DFA.evalFrom_of_append,act,ag]

private theorem triangleStep (j : ℕ) (lo : 2≤j) :
    (j+1)*(j+1+1)/2-3=j*(j+1)/2-3+(j+1) := by
  have base : 6≤j*(j+1) := (show 6≤2*(2+1) by decide).trans
    (Nat.mul_le_mul lo (Nat.add_le_add_right lo 1))
  rw [show (j+1)*(j+1+1)=j*(j+1)+2*(j+1) by ring]
  omega

theorem repeatFull (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (all : Trans M e c k) (chain : Two M e c l k)
    (B : ℕ) (prev : Turn M e (r-2) B) (j : ℕ) (lo : 2≤j) (hi : 2*j<r) :
    Turn M e (r-j) (B+(j-2)*(k+1)+(j*(j+1)/2-3)*(l+1)) := by
  induction j,lo using Nat.le_induction with
  | base => simpa using prev
  | succ j lo ih =>
    have p := ih (by omega)
    rw [show r-j=r-(j+1)+1 by omega] at p
    have t := riseFull M a r e c entry l k lk perm all chain (j+1) (by omega) hi _ p
    rw [triangleStep j lo,show j+1-2=j-2+1 by omega,Nat.add_mul,Nat.add_mul,one_mul]
    convert t using 1
    ring

theorem repeatCore (M : DFA α Q) (a : α) (r : ℕ) (lo : 7≤r)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (prev : Turn M e (r-2) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y})
    (j : ℕ) (jl : 2≤j) (hi : 2*j<r) :
    Turn M e (r-j) (B+(j*(j+1)/2-3+(j-2))*(l+1)) := by
  induction j,jl using Nat.le_induction with
  | base => simpa using prev
  | succ j jl ih =>
    have p := ih (by omega)
    rw [show r-j=r-(j+1)+1 by omega] at p
    have t := rise M a r e c entry l perm U pos st only (r-(j+1)) (by omega) (by omega)
      _ p h (hl.trans (Nat.le_add_right _ _)) s gate x y xy hit sub
    rw [show r-(r-(j+1))=j+1 by omega] at t
    rw [triangleStep j jl,show j+1-2=j-2+1 by omega]
    convert t using 1
    ring

#print axioms riseFull
#print axioms repeatFull
#print axioms repeatCore
end LongReturns.SplitWindow
