import Crossed

/-! No two-hole escape in a strongly connected permutation action
needs more than four letters, independent of the alphabet. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix

theorem apart (H : Edge → Prop) (size : ∀ E,H E → E.card=2) (start : ∃ E,H E)
    (none : ∀ i : I,∃ E,H E ∧ i∉E)
    (large : ∀ C : Edge,C.card≤3 → (∀ E,H E → E⊆C) → False) :
    ∃ E G,H E ∧ H G ∧ Disjoint E G := by
  classical
  by_contra! meet
  let B:=univ.filter H
  have mem (E : Edge) : E∈B ↔ H E:=by simp [B]
  obtain ⟨E,he⟩:=start
  obtain ⟨C,cc,cv⟩:=TwoHoleEscape.triangle B ⟨E,(mem E).mpr he⟩ (by simpa only [mem] using size)
    (by simpa only [mem] using none)
    (fun X hx Y hy => not_disjoint_iff_nonempty_inter.mp (meet X Y ((mem X).mp hx) ((mem Y).mp hy)))
  exact large C cc (fun U hu => cv U ((mem U).mpr hu))

set_option maxHeartbeats 900000 in
theorem moves {A : Set Perm} (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A, w.length≤4 ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  by_contra! blocked
  let D:=action A
  let L (w : List A) := H.image (fun i => D.evalFrom i w)
  let R (w : List A) := pre A F w
  let U (E : Edge) := ∃ w : List A,w.length≤2 ∧ L w=E
  let V (E : Edge) := ∃ w : List A,w.length≤2 ∧ R w=E
  have crossed (u v : List A) (le : u.length+v.length≤4) : ¬Disjoint (L u) (R v):=by
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by simpa using le))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have lc (w : List A) : (L w).card=2:=by
    obtain ⟨p,hp⟩:=eval_perm A w
    simp only [L,D,hp,card_image_of_injective _ p.injective,holes]
  have rc (w : List A) : (R w).card=2:=(size A F _ ((mem_orb A F _).mpr ⟨w,rfl⟩)).trans forbid
  have uc (E : Edge) (h : U E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc (E : Edge) (h : V E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have lv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,w.length≤n → L w⊆C) :
      2+n≤C.card:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at small;omega
    have b:=short_ball D reach H C (card_pos.mp (by omega)) proper n
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have rv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,w.length≤n → R w⊆C) :
      2+n≤C.card:=by
    have cf : Fᶜ≠univ:=by
      intro eq;have h:=congrArg Finset.card eq
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty:=card_pos.mp (by rw [card_compl];simp;omega)
    have b:=short_ball D reach Cᶜ Fᶜ cn cf n (by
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
      have b:=short_ball D reach Hᶜ ({i} : Edge)ᶜ nn proper 2 (by
        intro x hx w wl
        obtain ⟨y,hy,eq⟩:=mem_image.mp (all _ ⟨w,wl,rfl⟩)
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
      have b:=lv 2 C (by omega) (fun w wl => sub _ ⟨w,wl,rfl⟩)
      omega
  have vd : ∃ E G,V E ∧ V G ∧ Disjoint E G:=by
    apply apart V vc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have fp : F≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at forbid;omega
      have b:=short_ball D reach {i} F (by simp) fp 2 (by
        intro x hx w wl
        have ix : x=i:=by simpa using hx
        exact ix ▸ (mem_pre _ _ _ _).mp (all _ ⟨w,wl,rfl⟩))
      rw [card_singleton,forbid] at b;omega
    · intro C cc sub
      have b:=rv 2 C (by omega) (fun w wl => sub _ ⟨w,wl,rfl⟩)
      omega
  obtain ⟨u,ul,ue⟩ : ∃ u : List A,u.length≤1 ∧ L []≠L u:=by
    by_contra! eq
    have b:=lv 1 (L []) (by rw [lc];decide) (fun w wl => (eq w wl).ge)
    rw [lc] at b;omega
  obtain ⟨v,vl,ve⟩ : ∃ v : List A,v.length≤1 ∧ R []≠R v:=by
    by_contra! eq
    have b:=rv 1 (R []) (by rw [rc];decide) (fun w wl => (eq w wl).ge)
    rw [rc] at b;omega
  have um : ¬Disjoint (L []) (L u):=by
    intro d
    have le : (L []∪L u).card≤4:=by rw [card_union_of_disjoint d,lc,lc]
    have b:=rv 3 _ le (fun w wl => cover (rc _) d
      (fun h => crossed [] w (by simp;omega) h.symm) (fun h => crossed u w (by omega) h.symm))
    omega
  have vm : ¬Disjoint (R []) (R v):=by
    intro d
    have le : (R []∪R v).card≤4:=by rw [card_union_of_disjoint d,rc,rc]
    have b:=lv 3 _ le (fun w wl => cover (lc _) d (crossed w [] (by simp;omega)) (crossed w v (by omega)))
    omega
  have cross (E G : Edge) (e : U E) (g : V G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have front (w : List A) (wl : w.length≤1) (b : A) : U (push b.val (L w)):=by
    refine ⟨w++[b],by simp;omega,?_⟩
    simp [push,L,image_image,DFA.evalFrom_of_append,Function.comp_def,D,action]
  have rev (w : List A) (wl : w.length≤1) (b : A) : V (back b (R w)):=
    ⟨b::w,by simp;omega,pre_cons _ _ _ _⟩
  exact obstruction reach U V uc vc ud vd cross ⟨[],by simp,rfl⟩ ⟨u,by omega,rfl⟩ ue um
    ⟨[],by simp,rfl⟩ ⟨v,by omega,rfl⟩ ve vm
    (fun b => ⟨front _ (by simp) b,front _ ul b⟩) (fun b => ⟨rev _ (by simp) b,rev _ vl b⟩)

#print axioms moves
end LongReturns.FourMoves
