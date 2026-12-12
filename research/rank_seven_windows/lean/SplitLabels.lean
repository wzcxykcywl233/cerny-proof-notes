import LabelRoute
import GenericHoles

/-! At a nearly maximal nontransitive radius, the two deep closed pools
are the only nonempty proper closed subsets at a smaller radius. This
generalizes TwoPoolInheritance to any finite number of labels. -/
namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
def Invar {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) (X : Finset I) :=
  ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈X ↔ i∈X
def pool {Q : Type*} [Fintype Q] (c : Q → I) (X : Finset I) := univ.filter (fun q => c q∈X)
noncomputable def ball {α Q : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (X : Finset I) (j : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun q => ∃ i∈X,∃ w : List α, w.length≤j ∧ M.evalFrom (e i) w=q)

omit [Fintype I] [DecidableEq I] in
theorem ball_mem {α Q : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (X : Finset I) (j : ℕ) (q : Q) :
    q∈ball M e X j ↔ ∃ i∈X,∃ w : List α,w.length≤j ∧ M.evalFrom (e i) w=q := by
  classical
  simp [ball]
theorem grow {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (einj : Function.Injective e) (onto : Function.Surjective c)
    (X : Finset I) (ne : X.Nonempty) (proper : X≠univ) (j : ℕ) (inv : Invar M e c j X) :
    X.card+j≤(pool c X).card := by
  classical
  have pprop : pool c X≠univ := by
    obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact proper (eq_univ_of_forall all)
    obtain ⟨q,eq⟩ := onto i
    intro pp
    have hh : q∈pool c X := pp ▸ mem_univ _
    exact out (eq ▸ (mem_filter.mp hh).2)
  have h := short_ball M reach (X.image e) (pool c X) (ne.image _) pprop j (by
    intro q hq s sl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨mem_univ _,(inv s sl i).mpr hi⟩)
  rwa [card_image_of_injective _ einj] at h

theorem no_split {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (einj : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (O Z : Finset I) (znon : Z.Nonempty) (inc : Z⊂O) (proper : O≠univ)
    (big : Invar M e c k O) (small : Invar M e c l Z)
    (cap : (pool c O).card<O.card+k+l) : False := by
  classical
  let V := O\Z
  have vn : V.Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inc.le).mp inc))
  have subV : V⊆O := sdiff_subset
  have subZ : Z⊆O := inc.le
  have vi : Invar M e c l V := by
    intro s sl i
    simp only [V,mem_sdiff,big s (by omega) i,small s sl i]
  have bp : pool c O≠univ := by
    obtain ⟨i,hi⟩ : ∃ i,i∉O := by by_contra! h; exact proper (eq_univ_of_forall h)
    obtain ⟨q,eq⟩ := onto i
    intro hp
    have mem : q∈pool c O := hp ▸ mem_univ _
    exact hi (eq ▸ (mem_filter.mp mem).2)
  let B := ball M e O l
  have subsetBall (X : Finset I) (sub : X⊆O) (Xinv : Invar M e c l X)
      (q : Q) (hq : q∈ball M e X l) : q∈B ∧ c q∈X := by
    obtain ⟨i,hi,w,wl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    exact ⟨(ball_mem _ _ _ _ _).mpr ⟨i,sub hi,w,wl,rfl⟩,(Xinv w wl i).mpr hi⟩
  have eg (X : Finset I) (xn : X.Nonempty) (sub : X⊆O) (Xinv : Invar M e c l X) :
      X.card+l≤(ball M e X l).card := by
    have notAll : ball M e X l≠univ := by
      intro eq
      apply bp
      apply eq_univ_of_forall;intro q
      exact mem_filter.mpr ⟨mem_univ _,sub (subsetBall X sub Xinv q (eq ▸ mem_univ _)).2⟩
    have h := short_ball M reach (X.image e) (ball M e X l) (xn.image _) notAll l (by
      rintro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
    rwa [card_image_of_injective _ einj] at h
  have zball := eg Z znon subZ small
  have vball := eg V vn subV vi
  have dis : Disjoint (ball M e Z l) (ball M e V l) := by
    apply disjoint_left.mpr;intro q hz hv
    exact (mem_sdiff.mp (subsetBall V subV vi q hv).2).2 (subsetBall Z subZ small q hz).2
  have union : ball M e Z l ∪ ball M e V l ⊆ B :=
    union_subset (fun q h => (subsetBall Z subZ small q h).1) (fun q h => (subsetBall V subV vi q h).1)
  have all := card_le_card union
  rw [card_union_of_disjoint dis] at all
  have bn : B.Nonempty := by
    obtain ⟨i,hi⟩ := znon
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,subZ hi,[],by simp,rfl⟩⟩
  have ext := short_ball M reach B (pool c O) bn bp (k-l) (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := (big (v++w) (by simp;omega) i).mpr hi
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega


def Closed {γ : Type*} (D : DFA γ I) (T : Finset I) := ∀ i∈T,∀ b,D.step i b∈T

theorem inherit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (inj : Function.Injective e) (onto : Function.Surjective c)
    (j m : ℕ) (jm : j≤ m) (cap : Fintype.card Q<Fintype.card I+2*m+j)
    (perm : ∀ s : List α,s.length≤ m → Function.Injective (ret M e c s))
    (notFull : ¬∀ i r : I,∃ w : List (Letter α m),(action M e c m).evalFrom i w=r) :
    ∀ T : Finset I,T.Nonempty → T≠univ → Closed (action M e c j) T →
      (Invar M e c m T ∧ T.card+m≤(pool c T).card ∧
        ∀ S : Finset I,S.Nonempty → S≠univ → Closed (action M e c j) S → S=T ∨ S=Tᶜ) := by
  classical
  push Not at notFull
  obtain ⟨i,y,miss⟩:=notFull
  let D:=action M e c m
  let O:=univ.filter (fun z : I => ∃ w : List (Letter α m),D.evalFrom i w=z)
  have on : O.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩
  have op : O≠univ:=by
    intro eq
    obtain ⟨w,hw⟩:=(mem_filter.mp (show y∈O from eq ▸ mem_univ _)).2
    exact miss w hw
  have oi : Invar M e c m O:=by
    apply OrbitWindow.reflect M e c m m le_rfl perm
    intro x hx b _
    obtain ⟨w,hw⟩:=(mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,w++[b],by rw [DFA.evalFrom_of_append,hw];rfl⟩
  have cn : Oᶜ.Nonempty := by by_contra! h;apply op;simpa using congrArg (fun T : Finset I => Tᶜ) h
  have cip : Oᶜ≠univ := by
    intro h;obtain ⟨z,hz⟩ := on
    exact (mem_compl.mp (show z∈Oᶜ from h ▸ mem_univ _)) hz
  have ci : Invar M e c m Oᶜ := by intro w wl x;simp only [mem_compl,oi w wl x]
  have sc := grow M reach e c inj onto O on op m oi
  have st := grow M reach e c inj onto Oᶜ cn cip m ci
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext z;simp [pool]
  have oc := O.card_le_univ
  have pc := (pool c O).card_le_univ
  have cp := st
  rw [eq,card_compl,card_compl] at cp
  have cm : (pool c O).card<O.card+m+j := by omega
  have ccm : (pool c Oᶜ).card<Oᶜ.card+m+j := by rw [eq,card_compl,card_compl];omega
  have whole (U : Finset I) (up : U≠univ) (ui : Invar M e c m U) (room : (pool c U).card<U.card+m+j)
      (Z : Finset I) (zi : Invar M e c j Z) : U⊆Z ∨ Disjoint U Z := by
    by_cases dd : Disjoint U Z
    · exact Or.inr dd
    refine Or.inl ?_
    have un := not_disjoint_iff_nonempty_inter.mp dd
    have cut : Invar M e c j (U∩Z) := by intro w wl x;simp only [mem_inter,ui w (wl.trans jm) x,zi w wl x]
    by_contra no
    have strict : U∩Z⊂U := ssubset_of_subset_of_ne inter_subset_left (by
      intro eq;apply no;rw [←eq];exact inter_subset_right)
    exact no_split M reach e c inj onto j m jm U (U∩Z) un strict up ui cut room
  have classify (Z : Finset I) (hn : Z.Nonempty) (hp : Z≠univ) (zi : Invar M e c j Z) : Z=O ∨ Z=Oᶜ := by
    rcases whole O op oi cm Z zi with a|a <;> rcases whole Oᶜ cip ci ccm Z zi with b|b
    · exact (hp (eq_univ_of_forall (fun x => by by_cases hx : x∈O;exact a hx;exact b (mem_compl.mpr hx)))).elim
    · exact Or.inl (le_antisymm (fun x hx => by by_contra h;exact disjoint_left.mp b (mem_compl.mpr h) hx) a)
    · exact Or.inr (le_antisymm (fun x hx => mem_compl.mpr (fun h => disjoint_left.mp a h hx)) b)
    · obtain ⟨x,hx⟩ := hn
      by_cases h : x∈O
      · exact (disjoint_left.mp a h hx).elim
      · exact (disjoint_left.mp b (mem_compl.mpr h) hx).elim
  have casesOf (S : Finset I) (sn : S.Nonempty) (sp : S≠univ) (cs : Closed (action M e c j) S) : S=O ∨ S=Oᶜ :=
    classify S sn sp (OrbitWindow.reflect M e c j j le_rfl (fun w wl => perm w (wl.trans jm)) S
      (fun x hx b _ => cs x hx b))
  intro T tn tp ct
  have two:=casesOf T tn tp ct
  have tinv : Invar M e c m T:=by rcases two with eq|eq;rw [eq];exact oi;rw [eq];exact ci
  refine ⟨tinv,grow M reach e c inj onto T tn tp m tinv,?_⟩
  intro S sn sp cs
  rcases casesOf S sn sp cs with a|a <;> rcases two with b|b <;> simp [a,b]

#print axioms inherit
end LongReturns.SplitWindow

/- When a one-hole escape is blocked, a stable subset of the kernel pair
survives. On seven labels the complementary orbit can expose every pair
of some six labels to a five-set using at most two cheap moves. -/
namespace LongReturns.SplitWindow
open Finset
variable {γ I : Type} [Fintype I] [DecidableEq I]

theorem trapped (D : DFA γ I) (F : Finset I) (fc : F.card=2) (i : I)
    (stuck : ∀ w : List γ,w.length≤2 → D.evalFrom i w∈F) :
    ∃ U : Finset I,U.Nonempty ∧ U⊆F ∧ Closed D U:=by
  have start : i∈F:=stuck [] (by simp)
  by_cases fixed : ∀ b,D.step i b=i
  · exact ⟨{i},by simp,by simpa using start,by
      intro x hx b
      rw [mem_singleton] at hx ⊢
      rw [hx,fixed]⟩
  push Not at fixed
  obtain ⟨b,bn⟩:=fixed
  have hit : D.step i b∈F:=stuck [b] (by simp)
  have eq : ({i,D.step i b}:Finset I)=F:=eq_of_subset_of_card_le
    (by simp [insert_subset_iff,start,hit]) (by rw [fc,card_pair (Ne.symm bn)])
  refine ⟨F,⟨i,start⟩,Subset.rfl,?_⟩
  intro x hx c
  rw [←eq,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact stuck [c] (by simp)
  · exact stuck [b,c] (by simp)

omit [Fintype I] in
theorem expand (D : DFA γ I) (E : Finset I)
    (whole : ∀ S : Finset I,S.Nonempty → S⊂E → ¬Closed D S)
    (X C : Finset I) (xn : X.Nonempty) (proper : C⊂E)
    (m : ℕ) (inside : ∀ w : List γ,w.length≤ m → ∀ x∈X,D.evalFrom x w∈C) :
    X.card+m≤C.card:=by
  classical
  induction m generalizing X with
  | zero => exact card_le_card (show X⊆C from fun x hx => inside [] (by simp) x hx)
  | succ m ih =>
    have xc : X⊆C:=fun x hx => inside [] (by simp) x hx
    have leave:=whole X xn (lt_of_le_of_lt xc proper)
    unfold Closed at leave
    push Not at leave
    obtain ⟨x,hx,b,out⟩:=leave
    have sub : X⊆insert (D.step x b) X:=subset_insert _ _
    have g:=ih _ (xn.mono sub) (by
      intro w wl q hq
      rcases mem_insert.mp hq with rfl|h
      · exact inside (b::w) (by simp;omega) x hx
      · exact inside w (by omega) q h)
    rw [card_insert_of_notMem out] at g
    omega

set_option maxHeartbeats 1000000 in
theorem coverFive (D : DFA γ I) (perm : ∀ b,Function.Injective (fun i => D.step i b))
    (n : Fintype.card I=7) (F U : Finset I) (fc : F.card=2) (un : U.Nonempty)
    (uf : U⊆F) (su : Closed D U)
    (only : ∀ S : Finset I,S.Nonempty → S≠univ → Closed D S → S=U ∨ S=Uᶜ)
    (T : Finset I) (tc : T.card=5) (part : ∃ i∈T,i∈U) :
    (∃ w : List γ,w.length≤2 ∧ F⊆T.image (fun i => D.evalFrom i w)) ∨
    (U.card=2 ∧ ∃ X : Finset I,X.card=6 ∧ ∀ x∈X,∀ y∈X,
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
  have ec : E.card=7-U.card:=by rw [show E=Uᶜ from rfl,card_compl,n]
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
      have xc : (T.erase f).card=4:=by rw [card_erase_of_mem ft,tc]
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
    have size : ((Tᶜ).erase r).card=1:=by rw [card_erase_of_mem rT,card_compl,n,tc]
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
  refine Or.inr ⟨u2,insert g E,by rw [card_insert_of_notMem (show g∉E by simpa [E] using gu),ec,u2],?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|xe <;> rcases mem_insert.mp hy with rfl|ye
  · obtain ⟨w,wl,h,_⟩:=allg _ ze;exact ⟨w,wl,h,h⟩
  · exact allg _ ye
  · obtain ⟨w,wl,h,k⟩:=allg _ xe;exact ⟨w,wl,k,h⟩
  · obtain ⟨w,wl,out⟩:=fresh {x,y} card_le_two
    simp only [mem_insert,mem_singleton,not_or] at out
    exact ⟨w,wl,covers w _ xe out.1,covers w _ ye out.2⟩

#print axioms trapped
#print axioms coverFive
end LongReturns.SplitWindow
