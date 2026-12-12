import FourSteps

/-! Positive two-hole avoidance with two prices. If the budget of twice
the sum of the prices fails, the two pairs must coincide in an entire
cheap orbit. Three full moves and one cheap move always suffice. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth

theorem sameStable {A : Set Perm} (cheap : A→Prop)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (X Y : Edge) (x : X.card=2) (y : Y.card=2) (inter : ¬Disjoint X Y)
    (sx : Stable (action A) cheap X) (sy : Stable (action A) cheap Y) : X=Y:=by
  by_contra neq
  have less : X∩Y⊂Y:=by
    refine ⟨inter_subset_right,?_⟩
    intro s
    exact neq (eq_of_subset_of_card_le (s.trans inter_subset_left) (by omega)).symm
  have proper : Y≠univ:=by intro t;rw [t,card_univ,Fintype.card_fin] at y;omega
  apply chain (X∩Y) Y (not_disjoint_iff_nonempty_inter.mp inter) less proper _ sy
  intro i hi b cb
  exact mem_inter.mpr ⟨sx i (mem_inter.mp hi).1 b cb,sy i (mem_inter.mp hi).2 b cb⟩

set_option maxHeartbeats 2200000 in
theorem forced {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2)
    (W : ℕ) (room : 2*(K+L₀)≤W)
    (blocked : ∀ w : List A,cost p w≤W → ¬Disjoint (H.image (fun i => (action A).evalFrom i w)) F) :
    W<3*K+L₀ ∧ H=F ∧ Stable (action A) cheap F:=by
  classical
  have grows:=grow (action A) p cheap L₀ K lk cp fp reach chain
  let D:=action A
  let L (w : List A) := H.image (fun i => D.evalFrom i w)
  let R (w : List A) := pre A F w
  let U (E : Edge) := ∃ w : List A,cost p w≤K+L₀ ∧ L w=E
  let V (E : Edge) := ∃ w : List A,cost p w≤K+L₀ ∧ R w=E
  have crossed (u v : List A) (le : cost p u+cost p v≤W) : ¬Disjoint (L u) (R v):=by
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by simpa only [cost_append] using le))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have lc (w : List A) : (L w).card=2:=by
    obtain ⟨p,hp⟩:=eval_perm A w
    simp only [L,D,hp,card_image_of_injective _ p.injective,holes]
  have rc (w : List A) : (R w).card=2:=(size A F _ ((mem_orb A F _).mpr ⟨w,rfl⟩)).trans forbid
  have uc (E : Edge) (h : U E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc (E : Edge) (h : V E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have lv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,cost p w≤K+n*L₀ → L w⊆C) :
      2+(n+1)≤C.card:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at small;omega
    have b:=grows n H C (card_pos.mp (by omega)) proper
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have rv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,cost p w≤K+n*L₀ → R w⊆C) :
      2+(n+1)≤C.card:=by
    have cf : Fᶜ≠univ:=by
      intro eq;have h:=congrArg Finset.card eq
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty:=card_pos.mp (by rw [card_compl];simp;omega)
    have b:=grows n Cᶜ Fᶜ cn cf (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (sub w wl ((mem_pre _ _ _ _).mpr h))))
    rw [card_compl,card_compl,forbid] at b
    simp at b
    omega
  have ud : ∃ E G,U E ∧ U G ∧ Disjoint E G:=by
    apply apart U uc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have nn : (Hᶜ).Nonempty:=card_pos.mp (by rw [card_compl,holes];decide)
      have proper : ({i} : Edge)ᶜ≠univ:=by simp
      have b:=grows 1 Hᶜ ({i} : Edge)ᶜ nn proper (by
        intro x hx w wl
        obtain ⟨y,hy,eq⟩:=mem_image.mp (all _ ⟨w,by simpa using wl,rfl⟩)
        obtain ⟨p,hp⟩:=eval_perm A w
        apply mem_compl.mpr
        intro h
        have e := (mem_singleton.mp h).trans eq.symm
        change (action A).evalFrom x w=(action A).evalFrom y w at e
        rw [hp,hp] at e
        exact (mem_compl.mp hx) ((p.injective e).symm ▸ hy))
      rw [card_compl,card_compl,holes] at b
      simp at b
    · intro C cc sub
      have b:=lv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  have vd : ∃ E G,V E ∧ V G ∧ Disjoint E G:=by
    apply apart V vc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have fp' : F≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at forbid;omega
      have b:=grows 1 {i} F (by simp) fp' (by
        intro x hx w wl
        have ix : x=i:=by simpa using hx
        exact ix ▸ (mem_pre _ _ _ _).mp (all _ ⟨w,by simpa using wl,rfl⟩))
      rw [card_singleton,forbid] at b;omega
    · intro C cc sub
      have b:=rv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  obtain ⟨u,ul,ue⟩ : ∃ u : List A,cost p u≤K ∧ L []≠L u:=by
    by_contra! eq
    have b:=lv 0 (L []) (by rw [lc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [lc] at b;omega
  obtain ⟨v,vl,ve⟩ : ∃ v : List A,cost p v≤K ∧ R []≠R v:=by
    by_contra! eq
    have b:=rv 0 (R []) (by rw [rc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [rc] at b;omega
  have um (z : List A) (zl : cost p z≤K) : ¬Disjoint (L []) (L z):=by
    intro d
    have le : (L []∪L z).card≤4:=by rw [card_union_of_disjoint d,lc,lc]
    have b:=rv 2 _ le (fun w wl => cover (rc _) d
      (fun h => crossed [] w (by simp;omega) h.symm) (fun h => crossed z w (by omega) h.symm))
    omega
  have vm (z : List A) (zl : cost p z≤K) : ¬Disjoint (R []) (R z):=by
    intro d
    have le : (R []∪R z).card≤4:=by rw [card_union_of_disjoint d,rc,rc]
    have b:=lv 2 _ le (fun w wl => cover (lc _) d (crossed w [] (by simp;omega)) (crossed w z (by omega)))
    omega
  let U' (E : Edge) := ∃ w : List A,cost p w+(K+L₀)≤W ∧ L w=E
  let V' (E : Edge) := ∃ w : List A,cost p w+(K+L₀)≤W ∧ R w=E
  have extendU (E : Edge) (h : U E) : U' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have extendV (E : Edge) (h : V E) : V' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have uc' (E : Edge) (h : U' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc' (E : Edge) (h : V' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have ud' : ∃ E G,U' E ∧ U' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=ud;exact ⟨E,G,extendU _ e,extendU _ g,d⟩
  have vd' : ∃ E G,V' E ∧ V' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=vd;exact ⟨E,G,extendV _ e,extendV _ g,d⟩
  have crossL (E G : Edge) (e : U' E) (g : V G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have crossR (E G : Edge) (e : U E) (g : V' G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have hu : U (L []):=⟨[],by simp,rfl⟩
  have hu' : U (L u):=⟨u,by omega,rfl⟩
  have hv : V (R []):=⟨[],by simp,rfl⟩
  have hv' : V (R v):=⟨v,by omega,rfl⟩
  obtain ⟨T,ht,tf,uniq⟩:=center uc vc' ud vd' crossR hu hu' ue (um u ul)
    (extendV _ hv) (extendV _ hv') ve (vm v vl)
  have th : U T:=by rcases ht with h|h;exact h.symm ▸ hu;exact h.symm ▸ hu'
  have ft : V T:=by rcases tf with h|h;exact h.symm ▸ hv;exact h.symm ▸ hv'
  have tc:=uc _ th
  have front (w : List A) (wl : cost p w≤K) (b : A) (pb : p b+2*K+L₀≤W) : U' (push b.val (L w)):=by
    refine ⟨w++[b],by simp;omega,?_⟩
    simp [push,L,image_image,DFA.evalFrom_of_append,Function.comp_def,D,action]
  have rev (w : List A) (wl : cost p w≤K) (b : A) (pb : p b+2*K+L₀≤W) : V' (back b (R w)):=
    ⟨b::w,by simp;omega,pre_cons _ _ _ _⟩
  have re (b : A) (E : Edge) : back b (push b.val E)=E:=by simp [back,push,image_image,Function.comp_def]
  have keep (b : A) (pb : p b+2*K+L₀≤W) : push b.val T=T:=by
    have revT : V' (back b T):=by
      rcases tf with h|h <;> rw [h]
      · exact rev _ (by simp) b pb
      · exact rev _ vl b pb
    have ne : push b.val (L [])≠push b.val (L u):=by
      intro h
      exact ue ((re b _).symm.trans ((congrArg (back b) h).trans (re b _)))
    have meet : ¬Disjoint (push b.val (L [])) (push b.val (L u)):=by
      obtain ⟨z,za,zb⟩:=not_disjoint_iff.mp (um u ul)
      exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem b.val za,mem_image_of_mem b.val zb⟩
    obtain ⟨Z,zh,_,one⟩:=center uc' vc ud' vd crossL (front [] (by simp) b pb)
      (front u ul b pb) ne meet hv hv' ve (vm v vl)
    have key:=one _ (extendU _ th) ft
    rw [←key] at zh
    have land : U (back b T):=by
      rcases zh with h|h
      · rw [h,re];exact hu
      · rw [h,re];exact hu'
    have fixed:=uniq _ land revT
    exact back_inj b (by rw [re,fixed])
  have proper : T≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  have less : W<3*K+L₀:=by
    by_contra! high
    obtain ⟨x,hx,b,out⟩:=full_can_leave (action A) reach T (card_pos.mp (by omega)) proper
    exact out (keep b (by have := fp b;omega) ▸ (show (action A).step x b∈push b.val T from mem_image_of_mem _ hx))
  have cheapKeep (b : A) (bc : cheap b) : push b.val T=T:=keep b (by have :=cp b bc;omega)
  have st : Stable (action A) cheap T := fun i hi b bc =>
    (cheapKeep b bc) ▸ (show (action A).step i b∈push b.val T from mem_image_of_mem _ hi)
  have eqL : L []=H:=by simp [L]
  have eqR : R []=F:=pre_nil A F
  have interH : ¬Disjoint H T:=eqL ▸ crossL _ _ (extendU _ hu) ft
  have interF : ¬Disjoint F T:=by rw [←eqR];exact fun d => crossL _ _ (extendU _ th) hv d.symm
  have sh : Stable (action A) cheap H:=by
    intro i hi b bc
    by_cases same : L []=L [b]
    · have fixed : push b.val H=H:=by simpa [push,L,D,action] using same.symm
      exact fixed ▸ (show (action A).step i b∈push b.val H from mem_image_of_mem _ hi)
    have bl : cost p [b]≤K:=by simp;exact fp b
    obtain ⟨Z,hz,_,one⟩:=center uc vc' ud vd' crossR hu ⟨[b],by omega,rfl⟩ same (um _ bl)
      (extendV _ hv) (extendV _ hv') ve (vm _ vl)
    rw [←one _ th (extendV _ ft)] at hz
    have ht' : H=T:=by
      rcases hz with h|h
      · exact eqL.symm.trans h.symm
      · have key : push b.val H=T:=by rw [h];simp [push,L,D,action]
        exact (re b H).symm.trans ((congrArg (back b) (key.trans (cheapKeep b bc).symm)).trans (re b T))
    rw [ht'] at hi ⊢
    exact st _ hi b bc
  have sf : Stable (action A) cheap F:=by
    intro i hi b bc
    by_cases same : R []=R [b]
    · have h : i∈R [b]:=by rw [←same,eqR];exact hi
      exact (mem_pre _ _ _ _).mp h
    have bl : cost p [b]≤K:=by simp;exact fp b
    obtain ⟨Z,_,hz,one⟩:=center uc' vc ud' vd crossL (extendU _ hu) (extendU _ hu') ue
      (um _ ul) hv ⟨[b],by omega,rfl⟩ same (vm _ bl)
    rw [←one _ (extendU _ th) ft] at hz
    have ft' : F=T:=by
      rcases hz with h|h
      · exact eqR.symm.trans h.symm
      · have key : back b F=T:=by rw [h];simp [R,pre_cons]
        apply back_inj b
        rw [key];exact ((congrArg (back b) (cheapKeep b bc)).symm.trans (re b T)).symm
    rw [ft'] at hi ⊢
    exact st _ hi b bc
  exact ⟨less,(sameStable cheap chain H T holes tc interH sh st).trans
    (sameStable cheap chain F T forbid tc interF sf st).symm,sf⟩


theorem alternative {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2) :
    (∃ w : List A,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F) ∨
      (H=F ∧ Stable (action A) cheap F) := by
  classical
  by_cases hit : ∃ w : List A,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F
  · exact Or.inl hit
  push Not at hit
  exact Or.inr (forced p cheap L₀ K lk cp fp reach chain H F holes forbid _ le_rfl hit).2

theorem universal {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A,cost p w≤3*K+L₀ ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  by_contra! fail
  exact (lt_irrefl _) (forced p cheap L₀ K lk cp fp reach chain H F holes forbid _ (by omega) fail).1

#print axioms forced
#print axioms alternative
#print axioms universal
end LongReturns.FourMoves
