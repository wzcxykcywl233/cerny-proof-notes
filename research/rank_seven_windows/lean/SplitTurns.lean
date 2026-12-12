import SplitLabels

/-! A pair of short orbits acting on a five-set. The six-set collision
and the kernel pair need not use the same suffix. -/
namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
abbrev J := Fin 7
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem sixTurn (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : J→Q) (c : Q→J) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) :
    Turn M e 6 (Fintype.card Q-6+1+1+h.length):=by
  classical
  intro X xc
  let R:=univ.image s
  by_cases easy : ¬Set.InjOn s X
  · unfold Set.InjOn at easy
    push Not at easy
    obtain ⟨x,hx,y,hy,eq,d⟩:=easy
    exact ⟨h,s,by omega,gate,x,hx,y,hy,d,eq⟩
  have inj : Set.InjOn s X:=not_not.mp easy
  have low : 6≤R.card:=by
    have sub : X.image s⊆R:=image_mono s (subset_univ _)
    rw [←xc,←card_image_of_injOn inj]
    exact card_le_card sub
  have high : R.card≤6:=by
    by_contra! ge
    have ub:=R.card_le_univ
    have eq : R.card=(univ : Finset J).card:=by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset J)))
  let f (q : Q) : R:=⟨s (c q),mem_image_of_mem _ (mem_univ _)⟩
  have sur : Function.Surjective f:=by
    intro r
    obtain ⟨i,_,eq⟩:=mem_image.mp r.property
    obtain ⟨q,rfl⟩:=onto i
    exact ⟨q,Subtype.ext eq⟩
  let j : R ≃ X:=Fintype.equivOfCardEq (by simp only [Fintype.card_coe];omega)
  obtain ⟨w,wl,loss⟩:=short_fiber_collision M hs f sur (fun i => e (j i).val) (by rw [Fintype.card_coe];omega)
  unfold Function.Injective at loss
  push Not at loss
  obtain ⟨r,t,eq,ne⟩:=loss
  rw [Fintype.card_coe] at wl
  exact ⟨(w++[a])++h,fun i => s (c (M.evalFrom (e i) w)),by simp;omega,
    fun i => by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];change M.evalFrom (M.step _ a) h=_;rw [entry,gate],
    _,(j r).property,_,(j t).property,fun he => ne (j.injective (Subtype.ext he)),congrArg Subtype.val eq⟩

omit [Fintype Q] [DecidableEq Q] in
theorem rawTwo (M : DFA α Q) (a : α) (e : J→Q) (c : Q→J) (entry : ∀ q,M.step q a=e (c q))
    (j : ℕ) (w : List (Letter α j)) (wl : w.length≤2) :
    ∃ r : List α,r.length≤2*(j+1) ∧ ∀ i,M.evalFrom (e i) r=e ((action M e c j).evalFrom i w):=by
  have lim (u : List (Letter α j)) : cost fee u≤u.length*(j+1):=by
    induction u with
    | nil => simp
    | cons b u ih =>
      simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
      have :=b.property
      omega
  obtain ⟨r,rl,eff⟩:=realize M a e c entry j w
  exact ⟨r,rl.trans ((lim w).trans (Nat.mul_le_mul_right _ wl)),eff⟩

omit [Fintype Q] [DecidableEq Q] in
theorem land (M : DFA α Q) (e : J→Q) (X : Finset J) (u : List α) (f : J→J)
    (act : ∀ i,M.evalFrom (e i) u=e (f i)) (v : List α) (g : J→J)
    (eff : ∀ i,M.evalFrom (e i) v=e (g i))
    (x y : J) (ne : x≠y) (eq : g x=g y)
    (xx : x∈X.image f) (yy : y∈X.image f) :
    ∃ w : List α,∃ d : J→J,w.length≤u.length+v.length ∧ (∀ i,M.evalFrom (e i) w=e (d i)) ∧
      ∃ i∈X,∃ l∈X,i≠l ∧ d i=d l:=by
  obtain ⟨i,hi,ix⟩:=mem_image.mp xx
  obtain ⟨l,hl,ly⟩:=mem_image.mp yy
  refine ⟨u++v,g ∘ f,by simp,fun z => by rw [DFA.evalFrom_of_append,act,eff];rfl,
    i,hi,l,hl,fun h => ne (by rw [←ix,←ly,h]),?_⟩
  simp [ix,ly,eq]

theorem approach (M : DFA α Q) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e)
    (U T : Finset J) (tc : T.card=5) (m : ℕ) (rich : U.card+m≤(pool c U).card) (un : U.Nonempty) :
    ∃ w : List α,w.length≤Fintype.card Q-(U.card+m+4) ∧ ∃ i∈T,c (M.evalFrom (e i) w)∈U:=by
  classical
  by_contra! none
  have tn : T.Nonempty:=card_pos.mp (by omega)
  have pos:=card_pos.mpr un
  have proper : (pool c U)ᶜ≠univ:=by
    intro eq
    have n:=congrArg Finset.card eq
    rw [card_compl,card_univ] at n
    have top:=(pool c U).card_le_univ
    omega
  have b:=short_ball M reach (T.image e) (pool c U)ᶜ (tn.image _) proper
    (Fintype.card Q-(U.card+m+4)) (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
      exact mem_compl.mpr (fun h => none w wl i hi (mem_filter.mp h).2))
  rw [card_image_of_injective _ ei,card_compl] at b
  omega

set_option maxHeartbeats 900000 in
theorem fiveTurn (M : DFA α Q) (a : α) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (j m : ℕ) (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : J) (ne : x≠y) (hit : s x=s y)
    (U : Finset J) (un : U.Nonempty) (uf : U⊆{x,y}) (su : Closed (action M e c j) U)
    (rich : U.card+m≤(pool c U).card)
    (only : ∀ S : Finset J,S.Nonempty → S≠univ → Closed (action M e c j) S → S=U ∨ S=Uᶜ)
    (B : ℕ) (six : Turn M e 6 B)
    (C : ℕ) (c₁ : Fintype.card Q-(m+5)+1+2*(j+1)+h.length≤C)
    (c₂ : Fintype.card Q-(m+6)+1+2*(j+1)+B≤C) :
    Turn M e 5 C:=by
  classical
  intro T tc
  obtain ⟨w,wl,i,hi,inU⟩:=approach M reach e c ei U T tc m rich un
  let V:=T.image (ret M e c w)
  have eff (i : J) : M.evalFrom (e i) (w++[a])=e (ret M e c w i):=by simp [ret,row,DFA.evalFrom_of_append,entry]
  have pos:=card_pos.mpr un
  by_cases inj : Set.InjOn (ret M e c w) T
  swap
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,ii,l,li,eq,d⟩:=inj
    exact ⟨w++[a],_,by simp;omega,eff,i,ii,l,li,d,eq⟩
  have vc : V.card=5:=(card_image_of_injOn inj).trans tc
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun r => D.step r b):=perm _ b.property
  have part : ∃ q∈V,q∈U:=⟨_,mem_image_of_mem _ hi,inU⟩
  have setup (t : List (Letter α j)) (tl : t.length≤2) :
      ∃ z : List α,z.length≤w.length+1+2*(j+1) ∧
        ∀ q,M.evalFrom (e q) z=e (D.evalFrom (ret M e c w q) t):=by
    obtain ⟨r,rl,act⟩:=rawTwo M a e c entry j t tl
    exact ⟨(w++[a])++r,by simp;omega,fun q => by rw [DFA.evalFrom_of_append,eff,act]⟩
  have lift (t : List (Letter α j)) (q : J) (mem : q∈V.image (fun r => D.evalFrom r t)) :
      q∈T.image (fun i => D.evalFrom (ret M e c w i) t):=by
    simpa [V,image_image,Function.comp_def] using mem
  rcases coverFive D ip (by decide) _ U (card_pair ne) un uf su only V vc part with left|right
  · obtain ⟨t,tl,safe⟩:=left
    obtain ⟨z,zl,act⟩:=setup t tl
    obtain ⟨r,f,rl,fr,red⟩:=land M e T z _ act h s gate x y ne hit
      (lift _ _ (safe (by simp))) (lift _ _ (safe (by simp)))
    exact ⟨r,f,by omega,fr,red⟩
  · obtain ⟨u2,X,xc,pair⟩:=right
    obtain ⟨v,g,vl,gv,p,hp,q,hq,d,eq⟩:=six _ xc
    obtain ⟨t,tl,xx,yy⟩:=pair p hp q hq
    obtain ⟨z,zl,act⟩:=setup t tl
    obtain ⟨r,f,rl,fr,red⟩:=land M e T z _ act v g gv p q d eq (lift _ _ xx) (lift _ _ yy)
    exact ⟨r,f,by omega,fr,red⟩

#print axioms sixTurn
#print axioms fiveTurn
end LongReturns.SplitWindow
