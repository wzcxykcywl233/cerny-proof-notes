import FullThree

/-! Route for a prescribed merging pair. Two-hole avoidance is priced
separately from the three-label tail. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth ColorBall
open ChromaticFive PoolBalls AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

def Avoid (A : Set Perm) (p : A → ℕ) (B : ℕ) (F : Edge) := ∀ H : Edge,H.card=2 →
    ∃ w : List A,cost p w≤B ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F

theorem shorten {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L V : ℕ)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (avoid : Avoid A p V {x,y}) (R : Finset I) (size : R.card=5 ∨ R.card=4) :
    ∃ (t : List α) (T : Finset I), t.length≤(if R.card=5 then L else V)+h.length ∧
      T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
  classical
  let F : Finset I := {x,y}
  have ff : F.card=2 := card_pair xy
  obtain ⟨v,vl,safe⟩ : ∃ v : List A, cost p v≤(if R.card=5 then L else V) ∧
      Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
    rcases size with five|four
    · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
      obtain ⟨i,eq⟩ := card_eq_one.mp one
      obtain ⟨v,vl,out⟩ := single i F ff
      exact ⟨v,by simpa [five] using vl,by simpa [eq] using out⟩
    · have twoCard : Rᶜ.card=2 := by rw [card_compl,four];rfl
      obtain ⟨v,vl,safe⟩ := avoid Rᶜ twoCard
      exact ⟨v,by simpa [four] using vl,safe⟩
  obtain ⟨perm,hp⟩ := eval_perm A v
  obtain ⟨u,ul,act⟩ := raw v
  let V := R.image perm
  have covers (i : I) (hi : i∈F) : i∈V := by
    apply mem_image.mpr
    refine ⟨perm.symm i,?_,perm.apply_symm_apply _⟩
    by_contra out
    exact disjoint_left.mp safe (mem_image.mpr ⟨perm.symm i,mem_compl.mpr out,by rw [hp,perm.apply_symm_apply]⟩) hi
  have loss : (V.image s).card<V.card := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    have inj := injOn_of_card_image_eq eq
    exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
  have rv : V.card=R.card := card_image_of_injective _ perm.injective
  refine ⟨u++h,V.image s,?_,by omega,?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add_right (ul.trans vl) _
  · intro i hi
    refine ⟨s (perm i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
    rw [DFA.evalFrom_of_append,act,hp,gate]


theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L Z : ℕ)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (avoid : Avoid A p Z {x,y}) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤L+Z+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤Z+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := shorten M e A p L Z single raw h s gate x y xy hit avoid V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := shorten M e A p L Z single raw h s gate x y xy hit avoid R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

theorem pairKernel (A : Set Perm) (p : A → ℕ) (B v : ℕ)
    (four : Growth (action A) p v 4) (room : v≤B) (K : Edge) (kk : K.card=2) (esc : Avoid A p B K) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p B K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply ColorBall.cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := esc Tᶜ cc
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩



set_option maxHeartbeats 1000000 in
theorem target {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (n : Fintype.card Q=13)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v))
    (x y : I) (ne : x≠y) (hit : row M e c v x=row M e c v y)
    (W₀ W : ℕ) (hw : (k+1)+3*(l+1)≤W)
    (pass : ∀ p : generator M e c k → ℕ,
      (∀ i j,∃ u : List (generator M e c k),(action _).evalFrom i u=j) →
      (∀ b,p b≤k+1) → (∀ b,b.val∈generator M e c l → p b≤l+1) →
      Avoid (generator M e c k) p W₀ {x,y} ∧
      (Avoid (generator M e c k) p W {x,y} ∨
        ∀ T : Edge,T.card=3 → ∃ w : List (generator M e c k),cost p w≤W+11 ∧ pre _ {x,y} w⊆T)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+2*(k+1)+2*(l+1)+W₀+2*W+3*13 := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  change s x=s y at hit
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨preCost,cases⟩:=pass price move maxprice cp
  let R:=univ.image s
  have smallR : R.card≤5:=by
    have up:=R.card_le_univ
    by_contra! high
    have eq : R.card=(univ : Edge).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Edge)))
  have single : SingleHoleExit.Escapes price ((k+1)+(l+1)):=by
    simpa using SingleHoleExit.of_growth price _ (grow 1)
  obtain ⟨t,T,tl,tc,lands⟩:=compress M e A price _ W₀ single raw h s gate x y ne hit preCost R smallR
  let u:=a::(h++t)
  have three : PairIn M 3 (1+11+W+h.length):=by
    rcases cases with small|sweep
    · obtain ⟨color,_,tight⟩ := pairKernel A price W ((k+1)+3*(l+1))
        (grow 3) hw {x,y} (card_pair ne) small
      have easy (i j : I) (eq : color i=color j) : Cheap M (W+h.length) (e i) (e j) := by
        rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
        · exact Cheap.refl _ _ _
        obtain ⟨r,rl,act⟩ := raw w
        have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
          have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
          rw [DFA.evalFrom_of_append,act,gate]
          rcases mem_insert.mp mem with one|two
          · rw [one,hit]
          · rw [mem_singleton.mp two]
        exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
          (same i (by simp)).trans (same j (by simp)).symm⟩
      have b:=ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
      intro r inj
      obtain ⟨i,j,d,w,wl,eff⟩:=b r inj
      simp [n] at wl
      exact ⟨i,j,d,w,by omega,eff⟩
    · intro r _
      let g (i : Fin 3) := c (r i)
      by_cases inj : Function.Injective g
      swap
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i,j,eq,d⟩:=inj
        exact ⟨i,j,d,[a],by simp;omega,by simp [entry,show c (r i)=c (r j) from eq]⟩
      have card : (univ.image g).card=3:=by simp [card_image_of_injective _ inj]
      obtain ⟨w,wl,sub⟩:=sweep _ card
      obtain ⟨b,bl,eff⟩:=raw w
      obtain ⟨f,hf⟩:=eval_perm A w
      have get (q : I) (hq : q∈({x,y}:Edge)) :
          ∃ i : Fin 3,(action A).evalFrom (g i) w=q:=by
        have mem : f.symm q∈pre A {x,y} w:=(mem_pre _ _ _ _).mpr (by rw [hf,f.apply_symm_apply];exact hq)
        obtain ⟨i,_,eq⟩:=mem_image.mp (sub mem)
        exact ⟨i,by rw [eq,hf,f.apply_symm_apply]⟩
      obtain ⟨i,ix⟩:=get x (by simp)
      obtain ⟨j,jy⟩:=get y (by simp)
      have d : i≠j:=by intro eq;subst j;exact ne (ix.symm.trans jy)
      refine ⟨i,j,d,a::(b++h),by simp;omega,?_⟩
      have ev (z : Fin 3) : M.evalFrom (r z) (a::(b++h))=e (s ((action A).evalFrom (g z) w)):=by
        rw [DFA.evalFrom_cons,entry,DFA.evalFrom_of_append,eff,gate]
      rw [ev,ev,ix,jy,hit]
  obtain ⟨col,ok⟩ := SixOdd.bySpread M e _ (weightedSpread M e A price _ (grow 1) raw) _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands (s (c r)) (mem_image_of_mem _ (mem_univ _))
      exact mem_image.mpr ⟨i,hi,by simpa [u,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [n] at zl wl; simp only [u,List.length_append,List.length_cons];simp [h] at tl zl wl ⊢;omega⟩





#print axioms target
end LongReturns.FourMoves
