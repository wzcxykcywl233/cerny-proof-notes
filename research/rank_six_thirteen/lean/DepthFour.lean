import ThirteenFrontier


/-! A short exit from a kernel pair in a thirteen-state table. -/
namespace LongReturns.FourPool
open Finset PoolRows TwoPoolPartition CrossLayerWitness
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
section
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem invariantSplit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (inj : Function.Injective e) (onto : Function.Surjective c)
    (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (j m : ℕ) (jm : j≤ m) (cap : Fintype.card Q<Fintype.card I+2*m+j)
    (perm : ∀ s : List α,s.length≤ m → Function.Injective (row M e c s))
    (notFull : ¬∀ x : I,MulAction.orbit (Subgroup.closure (gen M e c (m+1))) x=Set.univ) :
    ∃ O : Finset I,O.Nonempty ∧ Oᶜ.Nonempty ∧ Invar M e c m O ∧
      (∀ w : List α,w.length≤ m+1 → Function.Injective (row M e c w) → ∀ x,row M e c w x∈O ↔ x∈O) ∧
      (Nav M e O (j+t.length) ∧ PoolEscape.CanExit M e O (j+t.length)) ∧
      (Nav M e Oᶜ (j+t.length) ∧ PoolEscape.CanExit M e Oᶜ (j+t.length)) := by
  classical
  push Not at notFull
  obtain ⟨i,proper⟩ := notFull
  let H := Subgroup.closure (gen M e c (m+1))
  let O := (MulAction.orbit H i).toFinset
  have omem (z : I) : z∈O ↔ z∈MulAction.orbit H i := Set.mem_toFinset
  have stay (w : List α) (wl : w.length≤ m+1) (wi : Function.Injective (row M e c w)) (x : I) :
      row M e c w x∈O ↔ x∈O := by
    let b := Equiv.ofBijective (row M e c w) (Finite.injective_iff_bijective.mp wi)
    have bm : b∈gen M e c (m+1) := ⟨w,wl,fun _ => rfl⟩
    let g : H := ⟨b,Subgroup.subset_closure bm⟩
    change g • x∈O ↔ x∈O
    rw [omem,omem,←MulAction.orbit_eq_iff,←MulAction.orbit_eq_iff,MulAction.orbit_smul]
  have oi : Invar M e c m O := fun w wl => stay w (by omega) (perm w wl)
  have on : O.Nonempty := ⟨i,(omem i).mpr (MulAction.mem_orbit_self _)⟩
  have op : O≠univ := by
    intro eq;apply proper
    exact Set.eq_univ_of_forall (fun x => (omem x).mp (eq ▸ mem_univ _))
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
  let A := gen M e c j
  have raw (g : Equiv.Perm I) (hg : g∈A) : Row M e g (j+t.length) := by
    obtain ⟨v,vl,act⟩ := hg
    exact ⟨v++t,by simp;omega,fun x => by rw [DFA.evalFrom_of_append,entry,act]⟩
  have nav (U : Finset I) (up : U≠univ) (ui : Invar M e c m U) (room : (pool c U).card<U.card+m+j) :
      Nav M e U (j+t.length) ∧ PoolEscape.CanExit M e U (j+t.length) := by
    have keep (g : Equiv.Perm I) (hg : g∈A) (x : I) : g x∈U ↔ x∈U := by
      obtain ⟨v,vl,act⟩ := hg
      simpa [row,act] using ui v (vl.trans jm) x
    have reaches (x : I) (hx : x∈U) (y : I) (hy : y∈U) : y∈MulAction.orbit (Subgroup.closure A) x := by
      let C := Subgroup.closure A
      let Z := (MulAction.orbit C x).toFinset
      have zi : Invar M e c j Z := by
        intro v vl i
        let f := row M e c v
        let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (perm v (vl.trans jm)))
        have hg : g∈A := ⟨v,vl,fun _ => rfl⟩
        let b : C := ⟨g,Subgroup.subset_closure hg⟩
        change b • i∈Z ↔ i∈Z
        simp only [Z,Set.mem_toFinset,←MulAction.orbit_eq_iff,MulAction.orbit_smul]
      rcases whole U up ui room Z zi with contain|dis
      · exact Set.mem_toFinset.mp (contain hy)
      · exact (disjoint_left.mp dis hx (Set.mem_toFinset.mpr (MulAction.mem_orbit_self _))).elim
    exact ⟨in_orbit M e A _ raw U keep reaches,PoolEscape.ofReach M e A _ raw U reaches⟩
  exact ⟨O,on,cn,oi,stay,nav O op oi cm,nav Oᶜ cip ci ccm⟩

end

abbrev I := Fin 6
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
include n reach ei onto

theorem cap (O : Finset I) (proper : O≠univ) (on : O.Nonempty) (stable : Invar M e c 3 O) :
    (pool c O).card≤O.card+4 := by
  have dn : Oᶜ.Nonempty := by
    by_contra! empty
    apply proper;simpa using congrArg (fun t : Finset I => tᶜ) empty
  have np : Oᶜ≠univ := by
    obtain ⟨i,hi⟩ := on
    intro eq
    exact (mem_compl.mp (show i∈Oᶜ from eq ▸ mem_univ _)) hi
  have step := grow M reach e c ei onto Oᶜ dn np 3 (by intro v vl i;simp [stable v vl i])
  have diff : pool c Oᶜ=(pool c O)ᶜ := by ext x;simp [pool]
  rw [diff,card_compl,card_compl,Fintype.card_fin] at step
  omega

theorem nested (O Y X : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yo : Y⊂O) (proper : O≠univ)
    (big : Invar M e c 3 O) (medium : Invar M e c 1 Y) (small : Invar M e c 1 X) : False := by
  classical
  have high := cap M e c n reach ei onto O proper ((xn.mono xy.le).mono yo.le) big
  have pp : pool c O ≠ univ := by
    obtain ⟨i,hi⟩ : ∃ i,i∉O := by by_contra! all;exact proper (eq_univ_of_forall all)
    obtain ⟨q,hq⟩ := onto i
    intro eq
    have mem : q∈pool c O := eq ▸ mem_univ _
    exact hi (hq ▸ (mem_filter.mp mem).2)
  let B := ball M e O 1
  have take (T : Finset I) (tn : T.Nonempty) (st : T⊆O) (inv : Invar M e c 1 T) :
      T.card+1≤(B.filter fun q => c q∈T).card := by
    have neq : (B.filter fun q => c q∈T)≠univ := by
      intro eq
      apply pp
      apply eq_univ_of_forall;intro q
      have mem : q∈B.filter (fun q => c q∈T) := eq ▸ mem_univ _
      exact mem_filter.mpr ⟨mem_univ _,st (mem_filter.mp mem).2⟩
    have h := short_ball M reach (T.image e) _ (tn.image _) neq 1 (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨(mem_ball _ _ _ _ _).mpr ⟨i,st hi,w,wl,rfl⟩,(inv w wl i).mpr hi⟩)
    rwa [card_image_of_injective _ ei] at h
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xy.le).mp xy))
  have en : (O\Y).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset yo.le).mp yo))
  have a1 := take X xn (xy.le.trans yo.le) small
  have a2 := take (Y\X) dn (sdiff_subset.trans yo.le) (by intro v vl i;simp [medium v vl i,small v vl i])
  have a3 := take (O\Y) en sdiff_subset (by intro v vl i;simp [big v (by omega) i,medium v vl i])
  let D (T : Finset I) := B.filter (fun q => c q∈T)
  have sub (X Y : Finset I) (h : X⊆Y) : D X⊆D Y := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,h (mem_filter.mp m).2⟩
  have diff (X Y : Finset I) : D (Y\X)=D Y\D X := by ext q;simp [D];tauto
  change X.card+1≤(D X).card at a1
  change (Y\X).card+1≤(D (Y\X)).card at a2
  change (O\Y).card+1≤(D (O\Y)).card at a3
  rw [diff,card_sdiff_of_subset (sub X Y xy.le),card_sdiff_of_subset xy.le] at a2
  rw [diff,card_sdiff_of_subset (sub Y O yo.le),card_sdiff_of_subset yo.le] at a3
  have b1 := card_le_card xy.le
  have b2 := card_le_card yo.le
  have b3 := card_le_card (sub X Y xy.le)
  have b4 := card_le_card (sub Y O yo.le)
  have b5 : (D O).card≤B.card := card_filter_le _ _
  have bn : B.Nonempty := card_pos.mp (by omega)
  have ext := short_ball M reach B (pool c O) bn pp 2 (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (mem_ball _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := (big (v++w) (by simp;omega) i).mpr hi
    simpa [row,DFA.evalFrom_of_append] using h)
  omega
include entry good
theorem eject (S X : Finset I) (large : 3≤S.card) (proper : S≠univ) (stable : Invar M e c 3 S)
    (pair : X.card=2) (inside : X⊆S) (h : I) (hh : h∈X) :
    ∃ p : Equiv.Perm I,Row M e p 5 ∧ p h∉X := by
  classical
  have upper := cap M e c n reach ei onto S proper (card_pos.mp (by omega)) stable
  have reflect (T : Finset (Fin 6)) (k : ℕ) (kle : k≤3)
      (fwd : ∀ v : List α,v.length≤k → ∀ i∈T,row M e c v i∈T) : Invar M e c k T := by
    intro v vl i
    have inj := good v (vl.trans kle)
    have sub : T.image (row M e c v) ⊆ T := image_subset_iff.mpr (fwd v vl)
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj])
    refine ⟨fun hv => ?_,fwd v vl i⟩
    rw [←eq] at hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hv
    exact inj he ▸ hj
  by_contra! no
  have kept (v : List α) (vl : v.length≤3) : row M e c v h∈X := by
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v vl))
    exact no p (PhysicalCut.castRow M e c [a] entry v 4 (by omega))
  have force (k l : ℕ) (kl : k+l=3) (kle : k≤3) (lle : l≤3)
      (move : ¬Invar M e c k {h}) : Invar M e c l X := by
    have someMove : ∃ v : List α,v.length≤k ∧ row M e c v h≠h := by
      by_contra! fix
      exact move (reflect _ k kle (fun v vl i hi => by rw [mem_singleton.mp hi,fix v vl];simp))
    obtain ⟨u,ul,diff⟩ := someMove
    have shape : X={h,row M e c u h} := by
      have sub : {h,row M e c u h}⊆X := insert_subset_iff.mpr ⟨hh,singleton_subset_iff.mpr (kept u (ul.trans kle))⟩
      exact (eq_of_subset_of_card_le sub (by rw [pair,card_pair diff.symm])).symm
    apply reflect _ l lle
    intro v vl i hi
    have cases' : i=h ∨ i=row M e c u h := by simpa [shape] using hi
    rcases cases' with rfl|rfl
    · exact kept v (vl.trans lle)
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good u (ul.trans kle)))
    let q := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v (vl.trans lle)))
    apply no (p.trans q)
    have hcost := PoolRows.comp (PhysicalCut.castRow M e c [a] entry u k ul)
      (PhysicalCut.castRow M e c [a] entry v l vl)
    rw [show k+[a].length+(l+[a].length)=5 by simp;omega] at hcost
    exact hcost
  have inc : X⊂S := ssubset_of_subset_of_ne inside (by intro eq;rw [eq] at pair;omega)
  have one : {h}⊂X := ssubset_of_subset_of_ne (singleton_subset_iff.mpr hh)
    (by intro eq;rw [←eq,card_singleton] at pair;omega)
  have nx : ¬Invar M e c 2 X := fun st =>
    no_split M reach e c ei onto 2 3 (by decide) S X ⟨h,hh⟩ inc proper stable st (by omega)
  have nh : ¬Invar M e c 2 {h} := fun st =>
    no_split M reach e c ei onto 2 3 (by decide) S {h} (singleton_nonempty h) (lt_trans one inc) proper stable st (by omega)
  have sx : Invar M e c 1 X := force 2 1 rfl (by decide) (by decide) nh
  have sh : Invar M e c 1 {h} := by by_contra neg;exact nx (force 1 2 rfl (by decide) (by decide) neg)
  exact nested M e c n reach ei onto S X {h} (singleton_nonempty h) one inc proper stable sx sh

end LongReturns.FourPool


/- A four-color gain from moving every possible hole outside a kernel pair. -/
namespace LongReturns.FourPool
open Finset SixPalette ChromaticFive PoolRows DefectRow TwoPoolPartition PoolEscape
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
section
open ChromaticFive
variable {α Q : Type*}
set_option maxHeartbeats 4000000 in
private theorem pack (M : DFA α Q) (e : Fin 6 → Q) (p : Fin 6 → Fin 6) (k B : ℕ)
    (size : (univ.image p).card=k)
    (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    ∃ c : Fin 6 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let P := univ.image p
  let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
  let pick (i : Fin 6) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
  intro y
  obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
  have eq : pick i=ix.symm y := Subtype.ext hi
  exact ⟨i,by simp [eq]⟩

set_option maxHeartbeats 4000000 in
private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 6 → Q} {a b i j : Fin 6}
    (edge : Cheap M B (e a) (e b)) (matchEdge : SixPalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

set_option maxHeartbeats 4000000 in
private theorem twoColors (M : DFA α Q) (e : Fin 6 → Q) (B : ℕ) (a b c d : Fin 6)
    (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
    (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
    (together : a=c → Cheap M B (e b) (e d)) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨card,classes⟩ := SixPalette.two_ok a b c d ab ad cb cd bd
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|p|p|⟨same,p⟩
  · exact Cheap.refl _ _ _
  · exact flip first p
  · exact flip second p
  · exact flip (together same) p

theorem colorFrom (M : DFA α Q) (e : Fin 6→Q) (B : ℕ)
    (away : ∀ x : Fin 6,∃ a b : Fin 6,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b)) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨a,b,ab,_,_,first⟩ := away 0
  obtain ⟨c,d,cd,ca,da,second⟩ := away a
  by_cases sep : c≠b ∧ d≠b
  · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
  have join (a b c d : Fin 6) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
      (edge : Cheap M B (e c) (e d)) : ∃ u,u≠a ∧ u≠b ∧ Cheap M B (e b) (e u) := by
    by_cases eq : c=b
    · subst c;exact ⟨d,da,cd.symm,edge⟩
    · have v : d=b := by by_contra h;exact no ⟨eq,h⟩
      subst d;exact ⟨c,ca,eq,edge.symm⟩
  obtain ⟨u,ua,ub,bu⟩ := join a b c d cd ca da sep second
  obtain ⟨s,t,st,sb,tb,third⟩ := away b
  by_cases sep2 : s≠a ∧ t≠a
  · exact twoColors M e B a b s t ab sep2.2.symm sb st tb.symm first third (fun eq => (sep2.1 eq.symm).elim)
  obtain ⟨v,vb,va,av⟩ := join b a s t st sb tb sep2 third
  by_cases uv : u=v
  · subst v
    exact twoColors M e B a b a u ab ua.symm ab ua.symm ub.symm first av (fun _ => bu)
  · exact twoColors M e B b u a v ub.symm vb.symm ua.symm va.symm uv bu av (fun eq => (ab eq.symm).elim)

end
section
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem single {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s : I → I) (S : Witness s) (A F : ℕ) (sr : Row M e s F) (mK : S.missed∈S.ker)
    (non : (univ.erase S.missed).Nonempty) (nav : Nav M e (univ.erase S.missed) A) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤t.length+F+
      RouteIteration.bank (SinglePointPool.price (Fintype.card I-1) A (Fintype.card Q-(Fintype.card I-1)+t.length) F) (Fintype.card I-1) := by
  classical
  let m := S.missed
  let D := univ.erase m
  have dc : D.card=Fintype.card I-1 := by simp [D]
  have dp : D≠univ := by intro eq;have h : m∈D := eq ▸ mem_univ _;exact notMem_erase _ _ h
  obtain ⟨w,wl,a,ha,exit⟩ := PhysicalCut.outside M reach e c ei onto D non dp
  let z := row M e c w
  have za : z a=m := by by_contra ne;exact exit (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have zr := PhysicalCut.castRow M e c t entry w (Fintype.card Q-D.card) wl
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have pick : ∃ y∈S.ker,y≠m := by
    by_cases eq : x=m
    · exact ⟨y,by simp [ker],eq ▸ xy.symm⟩
    · exact ⟨x,by simp [ker],eq⟩
  obtain ⟨y,yk,ym⟩ := pick
  have miss (x : I) : s x≠m := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [S.range] at mem;exact (mem_erase.mp mem).1
  obtain ⟨g,rg,one⟩ := SinglePointPool.reset M e m y a s z A (Fintype.card Q-D.card+t.length) F sr zr ym (mem_erase.mp ha).1
    (S.same _ mK _ yk) miss za nav
  obtain ⟨v,sync,b⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg D (S.range.le) one
  refine ⟨v,sync,?_⟩
  change v.length≤t.length+F+RouteIteration.bank (SinglePointPool.price D.card A (Fintype.card Q-D.card+t.length) F) D.card at b
  simpa only [dc] using b

end

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing) (a : α) (e : I→Q) (c : Q→I)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))

omit [Fintype Q] [DecidableEq Q] in
theorem kernelEdges (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (moves : ∀ i,∃ p : Equiv.Perm I,Row M e p 6 ∧ p i∉S.ker) :
    ∃ col : I→Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M 11 (e i) (e j) := by
  apply colorFrom
  intro i
  obtain ⟨p,pr,out⟩ := moves i
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have xin : x∈S.ker := by simp [ker]
  have yin : y∈S.ker := by simp [ker]
  have ne (x : I) (inK : x∈S.ker) : p.symm x≠i := by
    intro eq
    exact out (by rw [←eq,Equiv.apply_symm_apply];exact inK)
  obtain ⟨w,wl,eff⟩ := comp pr sr
  refine ⟨p.symm x,p.symm y,fun h => xy (p.symm.injective h),ne _ xin,ne _ yin,w,wl,?_⟩
  simp only [eff,Function.comp_apply,Equiv.apply_symm_apply,S.same x xin y yin]

omit [Fintype Q] [DecidableEq Q] in
theorem touched (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (O : Finset I) (nav : Nav M e O 3) (h : I) (hh : h∈O) (hit : h∈S.ker)
    (x : I) (hx : x∈O) : ∃ y,x≠y ∧ Cheap M 26 (e x) (e y) := by
  obtain ⟨p,pr,_,hp⟩ := nav {x} (singleton_nonempty _) (singleton_subset_iff.mpr hx) h hh
  have eq : p x=h := by simpa [eq_comm] using hp
  have cap : O.card≤6 := by simpa [I] using O.card_le_univ
  obtain ⟨w,wl,eff⟩ := comp pr sr
  rw [card_singleton] at wl
  have ex : 0 < (S.ker.erase h).card := by rw [card_erase_of_mem hit,S.size];decide
  obtain ⟨u,hu⟩ := card_pos.mp ex
  obtain ⟨diff,ku⟩ := mem_erase.mp hu
  refine ⟨p.symm u,?_,w,by omega,?_⟩
  · intro bad
    exact diff (by rw [←eq,bad,Equiv.apply_symm_apply])
  · rw [eff,eff,Function.comp_apply,Function.comp_apply,eq,Equiv.apply_symm_apply,S.same h hit u ku]

include reach n ei onto good entry
theorem oneExit (O : Finset I) (proper : O≠univ) (oi : Invar M e c 3 O)
    (s : I→I) (S : Witness s) (mO : S.missed∈O) (mK : S.missed∈S.ker)
    (out : ¬O⊆S.ker) (cross : ¬S.ker⊆O) :
    ∃ p : Equiv.Perm I,Row M e p 3 ∧ p S.missed∉S.ker := by
  classical
  let h := S.missed
  have on : O.Nonempty := ⟨_,mO⟩
  have high := cap M e c n reach ei onto O proper on oi
  have mov : ∃ w : List α,w.length≤2 ∧ row M e c w h≠h := by
    by_contra! fix
    have small : Invar M e c 2 {h} := by
      intro w wl i
      simp only [mem_singleton]
      have inj := good w (by omega)
      exact ⟨fun e => inj (e.trans (fix w wl).symm),fun e => e.symm ▸ fix w wl⟩
    have inc : {h}⊂O := ssubset_of_subset_of_ne (singleton_subset_iff.mpr mO)
      (by intro eq;apply out;rw [←eq];exact singleton_subset_iff.mpr mK)
    exact no_split M reach e c ei onto 2 3 (by decide) O {h} (singleton_nonempty h)
      inc proper oi small (by omega)
  obtain ⟨w,wl,wh⟩ := mov
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good w (by omega)))
  refine ⟨p,PhysicalCut.castRow M e c [a] entry w 2 wl,?_⟩
  intro inside
  apply cross
  have eq : {p h,h}=S.ker := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨inside,singleton_subset_iff.mpr mK⟩)
    (by rw [card_pair (show p h≠h from wh),S.size])
  rw [←eq]
  exact insert_subset_iff.mpr ⟨(oi w (by omega) h).mpr mO,singleton_subset_iff.mpr mO⟩

omit n reach ei onto good in
theorem rankFour (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (B : ℕ) (p : Equiv.Perm I) (pr : Row M e p B) (out : p S.missed∉S.ker) :
    ∃ z : List α,(univ.image (fun q => M.evalFrom q z)).card≤4 ∧ z.length≤11+B := by
  have sm := DefectRow.avoid s s S S p out
  obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ (comp (comp sr pr) sr)
  simp only [I,Fintype.card_fin] at sm
  change (univ.image (fun q => M.evalFrom q z)).card ≤ (univ.image (s ∘ p ∘ s)).card at rz
  exact ⟨z,by omega,by simp at zl;omega⟩

include hs
omit reach ei onto good in
theorem fast (t : List α) (tl : t.length=6) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (moves : ∀ i,∃ p : Equiv.Perm I,Row M e p 6 ∧ p i∉S.ker)
    (esc : ∃ p : Equiv.Perm I,Row M e p 5 ∧ p S.missed∉S.ker) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  obtain ⟨col,_,cp⟩ := kernelEdges M e s S sr moves
  have four : PairIn M 4 22 := by
    convert ChromaticFourTail.step M hs (k:=4) (by decide) e [a] c entry col 11 cp using 1
    simp [n]
  let R := univ.image (fun q => M.evalFrom q t)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ R) r5 (by simp [n])
  let ix : T ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let f (i : Fin 5) : Q := (ix.symm i).val
  let g (q : Q) := ix ⟨M.evalFrom q t,st (mem_image_of_mem _ (mem_univ q))⟩
  have ent (q : Q) : M.evalFrom q t=f (g q) := by simp [f,g]
  have inj : Function.Injective f := fun _ _ eq => ix.symm.injective (Subtype.ext eq)
  obtain ⟨p,_,hp⟩ := ChromaticFive.colorThree M f inj _ four
  have three : PairIn M 3 39 := by
    convert ChromaticFourTail.step M hs (k:=3) (by decide) f t g ent p _ hp using 1
    simp [n,tl]
  obtain ⟨q,qr,out⟩ := esc
  obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 5 q qr out
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) z rz _ _ four three
  exact ⟨w,hw,by omega⟩

end LongReturns.FourPool


/- The four-step intermediate window on thirteen states. -/
namespace LongReturns.FourPool
open Finset ChromaticFive PoolRows DefectRow TwoPoolPartition PoolEscape
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
variable (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))

include hs n reach ei onto entry good
set_option maxHeartbeats 1800000 in
theorem branch
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (O : Finset I) (m : List α) (ml : m.length≤4)
    (oi : Invar M e c 3 O) (dn : Oᶜ.Nonempty)
    (nav : Nav M e O 3) (other : Nav M e Oᶜ 3)
    (esc : CanExit M e O 3)
    (cross : ¬∀ i,row M e c m i∈O ↔ i∈O)
    (S : Witness (row M e c m)) (mO : S.missed∈O) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  let s := row M e c m
  let t := a::(m++[a])
  have sr : Row M e s 5 := PhysicalCut.castRow M e c [a] entry m 4 ml
  have bad : ¬Function.Injective s := by
    obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
    exact fun h => xy (h (S.same x (by simp [ker]) y (by simp [ker])))
  have tl : t.length=6 := by
    have high : ¬m.length≤3 := fun le => bad (good _ le)
    simp [t];omega
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := ThirteenOdd.five_image M a e c entry m bad
  have proper : O≠univ := by
    obtain ⟨x,hx⟩ := dn
    exact fun eq => (mem_compl.mp hx) (eq ▸ mem_univ _)
  by_cases mK : S.missed∈S.ker
  swap
  · obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 0 1 ⟨[],by simp,fun _ => rfl⟩ mK
    obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) _ r5 _ rz
    exact ⟨w,hw,by omega⟩
  by_cases inc : O⊆S.ker
  · have oc := card_le_card inc
    rw [S.size] at oc
    by_cases one : O.card=1
    · obtain ⟨x,equal⟩ := card_eq_one.mp one
      have mx : S.missed=x := mem_singleton.mp (equal ▸ mO)
      have ed : Oᶜ=univ.erase S.missed := by ext z;simp [equal,mx]
      rw [ed] at dn other
      obtain ⟨w,hw,wl⟩ := single M reach e c ei onto [a] entry s S 3 5 sr mK dn other
      rw [n,Fintype.card_fin,List.length_singleton] at wl
      exact ⟨w,hw,wl.trans (by decide)⟩
    have two : O.card=2 := by have pos := card_pos.mpr (show O.Nonempty from ⟨_,mO⟩);omega
    have ker : S.ker=O := (eq_of_subset_of_card_le inc (by rw [two,S.size])).symm
    have stay := PhysicalCut.retains M reach e c ei onto O dn 3 3 le_rfl oi good
      (by simp [n,I]) two m ml
    obtain ⟨b,hb,collapse,same⟩ := GateBlockGeometry.block s S O ker mO stay
    exfalso
    apply cross
    intro i
    constructor
    · intro h;by_contra no
      have outside : s i∈Oᶜ := by rw [←same];exact mem_image_of_mem s (mem_compl.mpr no)
      exact (mem_compl.mp outside) h
    · intro hi
      change s i∈O
      rw [collapse i hi]
      exact hb
  by_cases inside : S.ker⊆O
  · have big : 3≤O.card := by
      have lt := card_lt_card (ssubset_of_subset_of_ne inside (fun eq => inc eq.symm.le))
      rw [S.size] at lt
      exact lt
    have escape := eject M a e c n reach ei onto entry good O S.ker big proper oi S.size inside _ mK
    refine fast M hs a e c n entry t tl r5 s S sr ?_ escape
    intro i
    by_cases hi : i∈O
    · obtain ⟨p,pr,out⟩ := esc i hi _ inc
      rw [S.size] at pr
      exact ⟨p,pr,out⟩
    · exact ⟨1,⟨[],by simp,fun _ => rfl⟩,fun h => hi (inside h)⟩
  obtain ⟨b,bk,bo⟩ := not_subset.mp inside
  have alive (x : I) : ∃ y,x≠y ∧ Cheap M 26 (e x) (e y) := by
    by_cases hx : x∈O
    · exact touched M e s S sr O nav _ mO mK x hx
    · exact touched M e s S sr Oᶜ other b (mem_compl.mpr bo) bk x (mem_compl.mpr hx)
  obtain ⟨q,qr,out⟩ := oneExit M a e c n reach ei onto entry good O proper oi s S mO mK inc inside
  obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 3 q qr out
  obtain ⟨_,four,_⟩ := SixPrice.costs M hs a rank t r5
  rw [tl,n] at four
  change PairIn M 4 26 at four
  obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
  have three : PairIn M 3 38 := by
    convert ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp using 1
    simp [n]
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) z rz _ _ four three
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1200000 in
theorem four (rank : (univ.image (fun q => M.step q a)).card=6)
    (v : List α) (vl : v.length≤4) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  by_cases f3 : ThirteenOdd.Full M e c 3
  · have chain := ThirteenOdd.chainSelf M e c 3 f3
    obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 3 3 le_rfl chain f3 v bad
    exact ⟨w,hw,by omega⟩
  by_cases f4 : ThirteenOdd.Full M e c 4
  · have low := TwoPoolInheritance.inherit M reach e c ei onto 2 3 3 (by decide) le_rfl
      (by omega) good f3
    have chain : AdaptiveSixRoute.NoChain M e c 2 4 := by
      intro X Y xn xy yp sx sy
      apply low X Y xn xy yp
      · intro i hi g gh
        obtain ⟨u,ul,act⟩ := g.property
        exact sx i hi ⟨g.val,u,by omega,act⟩ gh
      · intro i hi g gh
        obtain ⟨u,ul,act⟩ := g.property
        exact sy i hi ⟨g.val,u,by omega,act⟩ gh
    obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 2 4 (by decide) chain f4 v bad
    exact ⟨w,hw,by omega⟩
  obtain ⟨O,on,dn,oi,stay,nav,other⟩ := invariantSplit M reach e c ei onto [a] entry
    2 3 (by decide) (by simp [n,I]) good f4
  obtain ⟨m,ml,cross⟩ := PhysicalCut.cross M reach e c ei onto O on dn 4 (by simp [n,I])
  have loss : ¬Function.Injective (row M e c m) := fun h => cross (stay m ml h)
  rcases GateBlockGeometry.classify (row M e c m) loss with low|high
  · have sr : Row M e (row M e c m) 5 := PhysicalCut.castRow M e c [a] entry m 4 ml
    obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ sr
    simp [I] at low
    have r : (univ.image (fun q => M.evalFrom q z)).card≤4 := by omega
    obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) z (by omega) z r
    exact ⟨w,hw,by simp at zl;omega⟩
  let S := Classical.choice high
  by_cases into : S.missed∈O
  · exact branch M hs a n reach e c ei onto entry good rank O m ml oi dn nav.1 other.1 nav.2 cross S into
  have ci : Invar M e c 3 Oᶜ := by intro w wl x;simp [oi w wl x]
  have out : ¬∀ i,row M e c m i∈Oᶜ ↔ i∈Oᶜ := by
    intro h
    apply cross
    intro i
    exact not_iff_not.mp (by simpa only [mem_compl] using h i)
  exact branch M hs a n reach e c ei onto entry good rank Oᶜ m ml ci (by simpa using on) other.1
    (by simpa using nav.1) other.2 out S (mem_compl.mpr into)

#print axioms four
end LongReturns.FourPool

