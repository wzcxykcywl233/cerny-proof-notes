import TwoBare
import BadDeletes
import GeneralSign

/-! Affine escape from a nearly spanning odd cycle. Projecting to the
letter image costs one, the linear test costs at most n-1. -/
namespace LongReturns.TightOdd
open Finset OddCycle ChromaticFive
variable {α Q I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem obstruction (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (g : ℕ) (short : ∀ m,m<g → ¬ClosedOdd R m) (Y : Finset I)
    (size : Y.card≤g) (fail : ¬Bicolour R Y) : ClosedOdd R g := by
  classical
  let E (i j : Y) := R i.val j.val
  have ex : ∃ n,ClosedOdd E n := by
    by_contra none
    obtain ⟨col,ok⟩:=color E (fun _ _ h => sym _ _ h) (fun n h => none ⟨n,h⟩)
    apply fail
    refine ⟨fun i => if h : i∈Y then col ⟨i,h⟩ else 0,?_⟩
    intro i hi j hj h
    simp only [dif_pos hi,dif_pos hj]
    exact ok _ _ h
  let n:=Nat.find ex
  have odd : ClosedOdd E n:=Nat.find_spec ex
  obtain ⟨f,endp,adj,inj⟩:=simple E n odd (fun _ h => Nat.find_min ex h)
  have count : n≤Y.card := by simpa using Fintype.card_le_of_injective _ inj
  have p : ClosedOdd R n:=⟨odd.1,_,fun t => (f t).val,rfl,congrArg Subtype.val endp,adj⟩
  rcases lt_or_eq_of_le (count.trans size) with h|h
  · exact (short n h p).elim
  · rwa [h] at p

theorem bareWeight (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (g : ℕ) (large : 7≤g) (size : 4*(Fintype.card I-g)<g)
    (small : ∀ X : Finset I,X.card<g → Bicolour R X)
    (ne : Nonempty I) :
    ∃ f : I→ℚ,(∃ i,f i≠0) ∧ ∀ X : Finset I,X.card≤g → ¬Bicolour R X → ∑ i∈X,f i=0 := by
  classical
  have short := noShort R (r:=g) small
  by_cases cyc : ClosedOdd R g
  · obtain ⟨x,y,xy,_,left,right⟩:=Window55.bareGeneral g large size R sym short cyc
    let f (z : I) : ℚ := (if z=x then 1 else 0) - (if z=y then 1 else 0)
    refine ⟨f,⟨x,by simp [f,xy]⟩,?_⟩
    intro X xc bad
    have eq : X.card=g := le_antisymm xc (by by_contra! lt;exact bad (small X lt))
    have force (p q : I) (cond : ∃ z,∀ t,R p t → t=q ∨ t=z) (px : p∈X) : q∈X := by
      by_contra out
      obtain ⟨z,nbr⟩:=cond
      have sz:=degreeTwo R sym X g (by omega) eq (fun V _ => small V) bad p px
      have less : hood R X p⊆{z} := by
        intro t ht
        obtain ⟨a,b⟩:=mem_filter.mp ht
        exact mem_singleton.mpr ((nbr t b).resolve_left (fun e => out (e ▸ a)))
      have :=card_le_card less
      rw [card_singleton,sz] at this
      omega
    have both : x∈X ↔ y∈X:=⟨force x y left,force y x right⟩
    simp [f,sum_sub_distrib,both]
  obtain ⟨i⟩:=ne
  exact ⟨fun _ => 1,⟨i,one_ne_zero⟩,fun X xc bad => (cyc (obstruction R sym g short X xc bad)).elim⟩

variable [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1000000 in
theorem through (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (u : List α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.evalFrom q u=e (c q))
    (g : ℕ) (large : 7≤g) (odd : g%2=1) (size : 4*(Fintype.card I-g)<g)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-1)) := by
  classical
  let R (i j : I) := ¬Cheap M B (e i) (e j)
  have small (Y : Finset I) (yc : Y.card<g) : Bicolour R Y := by
    obtain ⟨col,ok⟩:=pull M e _ _ paint Y (by omega)
    exact ⟨col,fun i hi j hj h eq => h (ok i hi j hj eq)⟩
  obtain ⟨f,⟨i,hi⟩,zero⟩:=bareWeight R (fun _ _ h p => h p.symm) g large size small ⟨c M.start⟩
  obtain ⟨q,rfl⟩:=onto i
  let S (x y : Q):= ¬Cheap M (B+u.length+(Fintype.card Q-1)) x y
  intro X xc
  suffices Bicolour S X by
    obtain ⟨col,ok⟩:=this
    exact ⟨col,fun x hx y hy eq => by by_contra h;exact ok x hx y hy h eq⟩
  apply OddCycle.extend S (fun _ _ h p => h p.symm) X (g-1) (by omega) (by omega)
  intro Y _ yc
  by_cases low : Y.card<g
  · obtain ⟨col,ok⟩:=paint Y (by omega)
    exact ⟨col,fun x hx y hy h eq => h (SplitWindow.inc (ok x hx y hy eq) (by omega))⟩
  have eq : Y.card=g:=by omega
  let idx : Fin g ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,avoid⟩:=SplitWindow.breakAt g (by omega) M hs (f ∘ c)
    (fun i => (idx i).val) reach q hi
  let b (x : Q) := c (M.evalFrom x v)
  let p (i : Fin g):=b (idx i).val
  let Z:=univ.image p
  have zc : Z.card≤g:=card_image_le.trans (by simp)
  have colorZ : Bicolour R Z := by
    by_contra bad
    have full : Z.card=g := le_antisymm zc (by by_contra! lt;exact bad (small Z lt))
    have inj : Set.InjOn p (univ : Finset (Fin g)) :=
      injOn_of_card_image_eq (by change Z.card=_;simpa using full)
    have z:=zero Z zc bad
    unfold Z at z
    rw [sum_image inj] at z
    exact avoid z
  obtain ⟨col,ok⟩:=colorZ
  have mem (x : Q) (hx : x∈Y) : b x∈Z :=
    mem_image.mpr ⟨idx.symm ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  refine ⟨col ∘ b,?_⟩
  intro x hx y hy h
  apply ok _ (mem x hx) _ (mem y hy)
  rintro ⟨w,wl,act⟩
  exact h ⟨v++u++w,by simp only [List.length_append];omega,by
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,b] using act⟩

#print axioms bareWeight
theorem escape (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (u : List α) (g : ℕ) (large : 7≤g) (odd : g%2=1)
    (size : 4*((univ.image (fun q => M.evalFrom q u)).card-g)<g)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-1)) := by
  let X:=univ.image (fun q => M.evalFrom q u)
  let c (q : Q) : X := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,h⟩:=mem_image.mp i.property
    exact ⟨q,Subtype.ext h⟩
  exact through M hs reach u Subtype.val c onto (fun _ => rfl) g large odd
    (by rw [Fintype.card_coe];exact size) B paint

#print axioms through
#print axioms escape
end LongReturns.TightOdd
