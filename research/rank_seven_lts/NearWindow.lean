import NineTen
import FirstGate
import FirstPrices
import RankSplice

/-!
# A first singular return just before the automatic transitivity threshold

This extends the two-pool argument of section 53 from seven labels to
arbitrary rank at least seven. All paths pay for the original letters.
The two closures below concern the rank-nine and rank-ten thresholds.
-/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type} [Fintype Q] [DecidableEq Q] {r : ℕ}

section
variable {γ I : Type} [Fintype I] [DecidableEq I]

theorem coverPair (D : DFA γ I) (perm : ∀ b,Function.Injective (fun i => D.step i b))
    (n : Fintype.card I=r) (big : 7≤r) (F U : Finset I) (fc : F.card=2) (un : U.Nonempty)
    (uf : U⊆F) (su : Closed D U)
    (only : ∀ S : Finset I,S.Nonempty → S≠univ → Closed D S → S=U ∨ S=Uᶜ)
    (T : Finset I) (tc : T.card=r-2) (part : ∃ i∈T,i∈U) :
    (∃ w : List γ,w.length≤2 ∧ F⊆T.image (fun i => D.evalFrom i w)) ∨
    (U.card=2 ∧ ∃ X : Finset I,X.card=r-1 ∧ ∀ x∈X,∀ y∈X,
      ∃ w : List γ,w.length≤2 ∧ x∈T.image (fun i => D.evalFrom i w) ∧ y∈T.image (fun i => D.evalFrom i w)):=by
  classical
  obtain ⟨f,ft,fu⟩:=part
  let E:=Uᶜ
  have whole (S : Finset I) (sn : S.Nonempty) (se : S⊂E) : ¬ Closed D S:=by
    intro st
    have proper : S≠univ:=by
      intro eq
      exact (mem_compl.mp (se.le (show f∈S from eq ▸ mem_univ _))) fu
    rcases only _ sn proper st with eq|eq
    · exact (mem_compl.mp (se.le (show f∈S from eq ▸ fu))) fu
    · exact se.ne eq
  have map (w : List γ) (i : I) : D.evalFrom i w∈U ↔ i∈U:=by
    have sub : U.image (fun j => D.evalFrom j w) ⊆ U:=by
      apply image_subset_iff.mpr
      intro j hj
      induction w generalizing j with
      | nil => exact hj
      | cons b w ih => exact ih _ (su j hj b)
    obtain ⟨p,hp⟩:=GenericHoles.eval_perm D perm w
    simp only [hp] at sub ⊢
    have eq:=eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ p.injective])
    exact ⟨fun h => by
      rw [←eq] at h
      obtain ⟨j,hj,h⟩:=mem_image.mp h
      exact p.injective h ▸ hj,fun h => sub (mem_image_of_mem _ h)⟩
  have em (w : List γ) (i : I) : D.evalFrom i w∈E ↔ i∈E:=by simp [E,map]
  have ue:=card_le_card uf
  have up:=card_pos.mpr un
  have ec : E.card=r-U.card:=by rw [show E=Uᶜ from rfl,card_compl,n]
  by_cases us : U.card=1
  · obtain ⟨q,eq⟩:=card_eq_one.mp us
    have fq : f=q:=mem_singleton.mp (eq ▸ fu)
    subst q
    obtain ⟨y,hy⟩:=card_pos.mp (show 0<(F.erase f).card by rw [card_erase_of_mem (uf fu),fc];decide)
    obtain ⟨yf,yy⟩:=mem_erase.mp hy
    have ff : ({f,y}:Finset I)=F:=eq_of_subset_of_card_le
      (by simp [insert_subset_iff,uf fu,yy]) (by rw [fc,card_pair (Ne.symm yf)])
    have ye : y∈E:=by simp [E,eq,yf]
    obtain ⟨w,wl,i,it,iy⟩ : ∃ w : List γ,w.length≤2 ∧ ∃ i∈T.erase f,D.evalFrom i w=y:=by
      by_contra! none
      have xc : (T.erase f).card=r-3:=by rw [card_erase_of_mem ft,tc];omega
      have b:=expand D E whole (T.erase f) (E.erase y) (card_pos.mp (by omega)) (erase_ssubset ye) 2 (by
        intro w wl i hi
        exact mem_erase.mpr ⟨none w wl i hi,(em w i).mpr (by simp [E,eq,(mem_erase.mp hi).1])⟩)
      rw [card_erase_of_mem ye] at b;omega
    have fixed : D.evalFrom f w=f:=mem_singleton.mp (eq ▸ (map w f).mpr fu)
    refine Or.inl ⟨w,wl,?_⟩
    rw [←ff]
    exact insert_subset_iff.mpr ⟨mem_image.mpr ⟨f,ft,fixed⟩,singleton_subset_iff.mpr
      (mem_image.mpr ⟨i,(mem_erase.mp it).2,iy⟩)⟩
  have u2 : U.card=2:=by omega
  have eq:=eq_of_subset_of_card_le uf (by omega)
  by_cases inside : U⊆T
  · exact Or.inl ⟨[],by simp,by simpa [←eq] using inside⟩
  obtain ⟨r,ru,rt⟩:=not_subset.mp inside
  have rem : ∃ z∈E,∀ y∈E,y≠z → y∈T:=by
    have rT : r∈Tᶜ:=mem_compl.mpr rt
    have size : ((Tᶜ).erase r).card=1:=by rw [card_erase_of_mem rT,card_compl,n,tc];omega
    obtain ⟨z,hz⟩:=card_eq_one.mp size
    have zr : z∈(Tᶜ).erase r:=hz ▸ mem_singleton_self _
    have ze : z∈E:=by
      apply mem_compl.mpr
      intro zu
      have zf : z≠f:=fun h => (mem_compl.mp (mem_erase.mp zr).2) (h ▸ ft)
      have small : ({r,f}:Finset I)=U:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,ru,fu]) (by rw [u2,card_pair (show r≠f by intro h;exact rt (h ▸ ft))])
      rw [←small,mem_insert,mem_singleton] at zu
      exact (zu.elim (mem_erase.mp zr).1 zf)
    refine ⟨z,ze,?_⟩
    intro y ye yz
    by_contra no
    have yr : y≠r:=fun h => (mem_compl.mp ye) (h ▸ ru)
    exact yz (mem_singleton.mp (hz ▸ (show y∈(Tᶜ).erase r from mem_erase.mpr ⟨yr,mem_compl.mpr no⟩)))
  obtain ⟨z,ze,all⟩:=rem
  have covers (w : List γ) (i : I) (ie : i∈E) (out : D.evalFrom z w≠i) :
      i∈T.image (fun j => D.evalFrom j w):=by
    obtain ⟨p,hp⟩:=GenericHoles.eval_perm D perm w
    obtain ⟨j,jw⟩:=p.surjective i
    have value : D.evalFrom j w=i:=(hp j).trans jw
    refine mem_image.mpr ⟨j,all _ ((em w j).mp (value ▸ ie)) ?_,value⟩
    intro h; exact out (h ▸ value)
  have fresh (C : Finset I) (le : C.card≤2) : ∃ w : List γ,w.length≤2 ∧ D.evalFrom z w∉C:=by
    by_contra! no
    have lt : C∩E⊂E:=ssubset_of_subset_of_ne inter_subset_right (by
      have b:=card_le_card (show C∩E⊆C from inter_subset_left)
      intro eq;rw [eq] at b;omega)
    have b:=expand D E whole {z} (C∩E) (by simp) lt 2 (by
      intro w wl i hi
      obtain rfl:=mem_singleton.mp hi
      exact mem_inter.mpr ⟨no w wl,(em w _).mpr ze⟩)
    rw [card_singleton] at b
    have sub:=card_le_card (show C∩E⊆C from inter_subset_left)
    omega
  obtain ⟨g,gu,allg⟩ : ∃ g∈U,∀ x∈E,∃ w : List γ,w.length≤2 ∧
      g∈T.image (fun j => D.evalFrom j w) ∧ x∈T.image (fun j => D.evalFrom j w):=by
    by_contra! fail
    choose bad be avoid using fail
    let Z:=U.attach.image (fun i => bad i.val i.property)
    have zc : Z.card≤2:=by simpa [u2] using (card_image_le (s:=U.attach) (f:=fun i => bad i.val i.property))
    obtain ⟨w,wl,out⟩:=fresh Z zc
    have ff : D.evalFrom f w∈U:=(map w f).mpr fu
    have ne : D.evalFrom z w≠bad _ ff:=fun e => out (mem_image.mpr ⟨⟨_,ff⟩,mem_attach _ _,e.symm⟩)
    exact avoid _ ff w wl (mem_image_of_mem _ ft) (covers _ _ (be _ ff) ne)
  refine Or.inr ⟨u2,insert g E,by rw [card_insert_of_notMem (show g∉E by simpa [E] using gu),ec,u2];omega,?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|xe <;> rcases mem_insert.mp hy with rfl|ye
  · obtain ⟨w,wl,h,_⟩:=allg _ ze;exact ⟨w,wl,h,h⟩
  · exact allg _ ye
  · obtain ⟨w,wl,h,k⟩:=allg _ xe;exact ⟨w,wl,k,h⟩
  · obtain ⟨w,wl,out⟩:=fresh {x,y} card_le_two
    simp only [mem_insert,mem_singleton,not_or] at out
    exact ⟨w,wl,covers w _ xe out.1,covers w _ ye out.2⟩

end

omit [DecidableEq Q] in
theorem oneMissing (big : 7≤r) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : (Fin r)→(Fin r)) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) :
    Turn M e (r-1) (Fintype.card Q-(r-1)+1+1+h.length):=by
  classical
  intro X xc
  let R:=univ.image s
  by_cases easy : ¬Set.InjOn s X
  · unfold Set.InjOn at easy
    push Not at easy
    obtain ⟨x,hx,y,hy,eq,d⟩:=easy
    exact ⟨h,s,by omega,gate,x,hx,y,hy,d,eq⟩
  have inj : Set.InjOn s X:=not_not.mp easy
  have low : (r-1)≤R.card:=by
    have sub : X.image s⊆R:=image_mono s (subset_univ _)
    rw [←xc,←card_image_of_injOn inj]
    exact card_le_card sub
  have high : R.card≤(r-1):=by
    by_contra! ge
    have ub:=R.card_le_univ
    have eq : R.card=(univ : Finset (Fin r)).card:=by simp only [card_univ,Fintype.card_fin] at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin r))))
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
theorem rawTwo (M : DFA α Q) (a : α) (e : (Fin r)→Q) (c : Q→(Fin r)) (entry : ∀ q,M.step q a=e (c q))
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
theorem land (M : DFA α Q) (e : (Fin r)→Q) (X : Finset (Fin r)) (u : List α) (f : (Fin r)→(Fin r))
    (act : ∀ i,M.evalFrom (e i) u=e (f i)) (v : List α) (g : (Fin r)→(Fin r))
    (eff : ∀ i,M.evalFrom (e i) v=e (g i))
    (x y : (Fin r)) (ne : x≠y) (eq : g x=g y)
    (xx : x∈X.image f) (yy : y∈X.image f) :
    ∃ w : List α,∃ d : (Fin r)→(Fin r),w.length≤u.length+v.length ∧ (∀ i,M.evalFrom (e i) w=e (d i)) ∧
      ∃ i∈X,∃ l∈X,i≠l ∧ d i=d l:=by
  obtain ⟨i,hi,ix⟩:=mem_image.mp xx
  obtain ⟨l,hl,ly⟩:=mem_image.mp yy
  refine ⟨u++v,g ∘ f,by simp,fun z => by rw [DFA.evalFrom_of_append,act,eff];rfl,
    i,hi,l,hl,fun h => ne (by rw [←ix,←ly,h]),?_⟩
  simp [ix,ly,eq]

theorem approach (big : 7≤r) (M : DFA α Q) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (ei : Function.Injective e)
    (U T : Finset (Fin r)) (tc : T.card=(r-2)) (m : ℕ) (rich : U.card+m≤(pool c U).card) (un : U.Nonempty) :
    ∃ w : List α,w.length≤Fintype.card Q-(U.card+m+(r-3)) ∧ ∃ i∈T,c (M.evalFrom (e i) w)∈U:=by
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
    (Fintype.card Q-(U.card+m+(r-3))) (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
      exact mem_compl.mpr (fun h => none w wl i hi (mem_filter.mp h).2))
  rw [card_image_of_injective _ ei,card_compl] at b
  omega

set_option maxHeartbeats 900000 in
theorem twoMissing (big : 7≤r) (M : DFA α Q) (a : α) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (j m : ℕ) (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (h : List α) (s : (Fin r)→(Fin r)) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : (Fin r)) (ne : x≠y) (hit : s x=s y)
    (U : Finset (Fin r)) (un : U.Nonempty) (uf : U⊆{x,y}) (su : Closed (action M e c j) U)
    (rich : U.card+m≤(pool c U).card)
    (only : ∀ S : Finset (Fin r),S.Nonempty → S≠univ → Closed (action M e c j) S → S=U ∨ S=Uᶜ)
    (B : ℕ) (six : Turn M e (r-1) B)
    (C : ℕ) (c₁ : Fintype.card Q-(m+(r-2))+1+2*(j+1)+h.length≤C)
    (c₂ : Fintype.card Q-(m+(r-1))+1+2*(j+1)+B≤C) :
    Turn M e (r-2) C:=by
  classical
  intro T tc
  obtain ⟨w,wl,i,hi,inU⟩:=approach big M reach e c ei U T tc m rich un
  let V:=T.image (ret M e c w)
  have eff (i : (Fin r)) : M.evalFrom (e i) (w++[a])=e (ret M e c w i):=by simp [ret,row,DFA.evalFrom_of_append,entry]
  have pos:=card_pos.mpr un
  by_cases inj : Set.InjOn (ret M e c w) T
  swap
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,ii,l,li,eq,d⟩:=inj
    exact ⟨w++[a],_,by simp;omega,eff,i,ii,l,li,d,eq⟩
  have vc : V.card=(r-2):=(card_image_of_injOn inj).trans tc
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun r => D.step r b):=perm _ b.property
  have part : ∃ q∈V,q∈U:=⟨_,mem_image_of_mem _ hi,inU⟩
  have setup (t : List (Letter α j)) (tl : t.length≤2) :
      ∃ z : List α,z.length≤w.length+1+2*(j+1) ∧
        ∀ q,M.evalFrom (e q) z=e (D.evalFrom (ret M e c w q) t):=by
    obtain ⟨r,rl,act⟩:=rawTwo M a e c entry j t tl
    exact ⟨(w++[a])++r,by simp;omega,fun q => by rw [DFA.evalFrom_of_append,eff,act]⟩
  have lift (t : List (Letter α j)) (q : (Fin r)) (mem : q∈V.image (fun r => D.evalFrom r t)) :
      q∈T.image (fun i => D.evalFrom (ret M e c w i) t):=by
    simpa [V,image_image,Function.comp_def] using mem
  rcases coverPair D ip (Fintype.card_fin _) big _ U (card_pair ne) un uf su only V vc part with left|right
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


omit [Fintype Q] [DecidableEq Q] in
theorem loosen {M : DFA α Q} {e : Fin r → Q} {i A B : ℕ}
    (h : Turn M e i A) (le : A ≤ B) : Turn M e i B := by
  intro X xc
  obtain ⟨w,f,wl,hw,red⟩:=h X xc
  exact ⟨w,f,wl.trans le,hw,red⟩

set_option maxHeartbeats 1000000 in
theorem middleTurns (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ q t : Q,∃ w : List α,M.evalFrom q w=t)
    (big : 7≤r) (e : Fin r→Q) (c : Q→Fin r) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (j l m A C : ℕ) (jm : j ≤ m) (lm : l ≤ m) (before : m<v.length)
    (third : Fintype.card Q<r+3*l) (room : Fintype.card Q<r+2*m+j)
    (first : m+1+(l+1)+(v.length+1)≤A) (cheap : 2*(j+1)+(v.length+1)≤A)
    (solo : Fintype.card Q-(m+(r-2))+1+2*(j+1)+(v.length+1)≤C)
    (both : Fintype.card Q-(m+(r-1))+1+2*(j+1)+
      (Fintype.card Q-(r-1)+1+1+(v.length+1))≤C) :
    Turn M e (r-1) A ∨ Turn M e (r-2) C := by
  classical
  have perm (u : List α) (ul : u.length ≤ m) :=earlier u (by omega)
  by_cases miss : Trans M e c m
  · have two:=thirds M reach e c l m lm (by simpa using third) (fun u hu=>perm u (by omega))
    have turn:=(turns M a e c entry (by simp;omega) l m lm perm miss two v bad).1
    rw [Fintype.card_fin] at turn
    exact Or.inl (loosen turn first)
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin r) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have coll : ∃ x y : (Fin r),x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset (Fin r):={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans jm)
  by_cases out : ∀ i : (Fin r),∃ w : List (Letter α j),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset (Fin r)) (hc : H.card=Fintype.card (Fin r)-(r-1)) :
        ∃ w : List (Letter α j),cost fee w≤2*(j+1) ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F:=by
      obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by rw [Fintype.card_fin] at hc;omega)
      obtain ⟨w,wl,d⟩:=out i
      have lim (t : List (Letter α j)) : cost fee t≤t.length*(j+1):=by
        induction t with
        | nil => simp
        | cons b t ih =>
          simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
          have :=b.property
          omega
      exact ⟨w,(lim w).trans (Nat.mul_le_mul_right _ wl),by simpa using d⟩
    have step:=fromAvoid M e D fee ip (realize M a e c entry j) h s gate x y ne hit (r-1) (2*(j+1)) avoid
    exact loosen step (by omega)
  · right
    push Not at out
    obtain ⟨i,stay⟩:=out
    obtain ⟨U,un,uf,su⟩:=trapped D F fc i stay
    have proper : U≠univ:=by
      intro eq;have b:=card_le_card uf;rw [eq,card_univ,Fintype.card_fin] at b;omega
    obtain ⟨_,rich,only⟩:=inherit M reach e c ei onto j m jm
      (by simpa using room) perm miss U un proper su
    have back:=oneMissing big M hs a e c onto entry h s gate bad
    exact twoMissing big M a reach e c ei entry j m (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ back C (by omega) (by omega)


private theorem dropOne (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1200000 in
theorem nineMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=52)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 9→Q) (c : Q→Fin 9) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 21≤v.length) (hi : v.length≤22) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2601 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 9) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 4 15 20 60 104
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤8:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 9)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 9))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤8:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 8 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤7 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 8 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length≤24:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤197 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤6 ∧ PairIn M 6 156:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 7 9 (by decide) (by decide) (by decide) e c entry onto 60 small
      have q:=reuse M hs [a] 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 7 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp [n] at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 104 first large
      have p:=LowWord.localPrice M hs [a] 6 9 (by decide) (by decide) (by decide) e c entry onto 104 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
  obtain ⟨z,zl,rz,p6⟩:=result
  obtain ⟨z5,l5,r5⟩ := dropOne M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
  obtain ⟨z4,l4,r4⟩ := dropOne M 5 _ p5 z5 r5
  have p4 := reuse M hs u 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ru _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l4 wl
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1200000 in
theorem tenMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=77)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 34≤v.length) (hi : v.length≤34) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5776 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 2 23 33 93 147
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤9:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 10)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 10))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 9 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤8 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 9 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length≤36:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤293 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤7 ∧ PairIn M 7 237:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto 93 small
      have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp [n] at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 147 first large
      have p:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto 147 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
  obtain ⟨z,zl,rz,p7⟩:=result
  obtain ⟨y,yl,ry⟩:=keep _ first
  obtain ⟨z6,l6,r6⟩ := dropOne M 7 _ p7 z rz
  have p6 := reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
  obtain ⟨z5,l5,r5⟩ := dropOne M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
  obtain ⟨z4,l4,r4⟩ := dropOne M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l5 l4 wl
  exact ⟨w,hw,by omega⟩


theorem nineAt (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=9)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (n : Fintype.card Q=52) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2601 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 9 (by decide) rank
  by_cases kd : (Fintype.card Q-9)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=nineLinear M hs reach a e c entry v bad earlier (by omega) kd (by omega)
    exact ⟨w,hw,by omega⟩
  by_cases lo : 21≤v.length
  · exact nineMiddle M hs a n reach e c ei onto entry v bad earlier lo (by omega)
  obtain ⟨w,hw,wl⟩:=nineEarly M hs (by omega) [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

set_option maxRecDepth 4096 in
theorem nineSquareFrom52 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 52≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases next : 53≤Fintype.card Q
  · exact nineSquare M hs a rank next
  have size : Fintype.card Q=52:=by omega
  rw [size]
  refine RankSplice.assemble M hs a 9 52 size rank
    (fun i => if i=52 then 2601 else nineBound i) (fun i => 44*i-182) 2601
    ?_ ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D sync r reach lower
    split
    · exact nineAt D sync a r reach (by assumption)
    · exact nineStrong D sync a r reach lower
  · intro I _ _ D sync r lower
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.eight D sync lower [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo; simp only [if_neg (ne_of_lt lt),nineBound]; omega
  · intro i lt lo; omega

#print axioms nineAt
#print axioms nineSquareFrom52

theorem tenAt (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (n : Fintype.card Q=77) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5776 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 10 (by decide) rank
  by_cases kd : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenLinear M hs reach a e c entry v bad earlier (by omega) kd (by omega)
    exact ⟨w,hw,by omega⟩
  by_cases lo : 34≤v.length
  · exact tenMiddle M hs a n reach e c ei onto entry v bad earlier lo (by omega)
  obtain ⟨w,hw,wl⟩:=tenEarly M hs (by omega) [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

set_option maxRecDepth 4096 in
theorem tenSquareFrom77 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 77≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases next : 78≤Fintype.card Q
  · exact tenSquare M hs a rank next
  have size : Fintype.card Q=77:=by omega
  rw [size]
  refine RankSplice.assemble M hs a 10 77 size rank
    (fun i => if i=77 then 5776 else tenBound i) (fun i => 66*i-324) 5776
    ?_ ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D sync r reach lower
    split
    · exact tenAt D sync a r reach (by assumption)
    · exact tenStrong D sync a r reach lower
  · intro I _ _ D sync r lower
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.nine D sync lower [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo; simp only [if_neg (ne_of_lt lt),tenBound]; omega
  · intro i lt lo; omega

#print axioms tenAt
#print axioms tenSquareFrom77

end LongReturns.NearWindow
