import PoolEscape

/-! When two deep pools nearly fill the table, their separate short return
orbits must already fill the same two blocks. The conclusion includes
original-alphabet navigation from any nonempty subset. -/
namespace TwoPoolPartition
open Finset PoolRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {I : Type*} [Fintype I] [DecidableEq I]
def row {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (w : List α) (i : I) :=
  c (M.evalFrom (e i) w)
def Invar {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) (X : Finset I) :=
  ∀ w : List α,w.length≤k → ∀ i,row M e c w i∈X ↔ i∈X
def pool {Q : Type*} [Fintype Q] (c : Q → I) (X : Finset I) := univ.filter (fun q => c q∈X)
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
  let B := CrossLayerWitness.ball M e O l
  have subsetBall (X : Finset I) (sub : X⊆O) (Xinv : Invar M e c l X)
      (q : Q) (hq : q∈CrossLayerWitness.ball M e X l) : q∈B ∧ c q∈X := by
    obtain ⟨i,hi,w,wl,rfl⟩ := (CrossLayerWitness.mem_ball _ _ _ _ _).mp hq
    exact ⟨(CrossLayerWitness.mem_ball _ _ _ _ _).mpr ⟨i,sub hi,w,wl,rfl⟩,(Xinv w wl i).mpr hi⟩
  have eg (X : Finset I) (xn : X.Nonempty) (sub : X⊆O) (Xinv : Invar M e c l X) :
      X.card+l≤(CrossLayerWitness.ball M e X l).card := by
    have notAll : CrossLayerWitness.ball M e X l≠univ := by
      intro eq
      apply bp
      apply eq_univ_of_forall;intro q
      exact mem_filter.mpr ⟨mem_univ _,sub (subsetBall X sub Xinv q (eq ▸ mem_univ _)).2⟩
    have h := short_ball M reach (X.image e) (CrossLayerWitness.ball M e X l) (xn.image _) notAll l (by
      rintro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (CrossLayerWitness.mem_ball _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
    rwa [card_image_of_injective _ einj] at h
  have zball := eg Z znon subZ small
  have vball := eg V vn subV vi
  have dis : Disjoint (CrossLayerWitness.ball M e Z l) (CrossLayerWitness.ball M e V l) := by
    apply disjoint_left.mpr;intro q hz hv
    exact (mem_sdiff.mp (subsetBall V subV vi q hv).2).2 (subsetBall Z subZ small q hz).2
  have union : CrossLayerWitness.ball M e Z l ∪ CrossLayerWitness.ball M e V l ⊆ B :=
    union_subset (fun q h => (subsetBall Z subZ small q h).1) (fun q h => (subsetBall V subV vi q h).1)
  have all := card_le_card union
  rw [card_union_of_disjoint dis] at all
  have bn : B.Nonempty := by
    obtain ⟨i,hi⟩ := znon
    exact ⟨e i,(CrossLayerWitness.mem_ball _ _ _ _ _).mpr ⟨i,subZ hi,[],by simp,rfl⟩⟩
  have ext := short_ball M reach B (pool c O) bn bp (k-l) (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (CrossLayerWitness.mem_ball _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := (big (v++w) (by simp;omega) i).mpr hi
    simpa [row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega

theorem partition {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (inj : Function.Injective e) (onto : Function.Surjective c)
    (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (j m : ℕ) (jm : j≤ m) (cap : Fintype.card Q<Fintype.card I+2*m+j)
    (perm : ∀ s : List α,s.length≤ m → Function.Injective (row M e c s))
    (notFull : ¬∀ x : I,MulAction.orbit (Subgroup.closure (gen M e c m)) x=Set.univ) :
    ∃ O : Finset I,O.Nonempty ∧ Oᶜ.Nonempty ∧ Invar M e c m O ∧
      (Nav M e O (j+t.length) ∧ PoolEscape.CanExit M e O (j+t.length)) ∧
      (Nav M e Oᶜ (j+t.length) ∧ PoolEscape.CanExit M e Oᶜ (j+t.length)) := by
  classical
  push Not at notFull
  obtain ⟨i,proper⟩ := notFull
  let H := Subgroup.closure (gen M e c m)
  let O := (MulAction.orbit H i).toFinset
  have omem (z : I) : z∈O ↔ z∈MulAction.orbit H i := Set.mem_toFinset
  have oi : Invar M e c m O := by
    intro w wl x
    let f := row M e c w
    let b := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (perm w wl))
    have bm : b∈gen M e c m := ⟨w,wl,fun _ => rfl⟩
    let g : H := ⟨b,Subgroup.subset_closure bm⟩
    change g • x∈O ↔ x∈O
    rw [omem,omem,←MulAction.orbit_eq_iff,←MulAction.orbit_eq_iff,MulAction.orbit_smul]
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
  exact ⟨O,on,cn,oi,nav O op oi cm,nav Oᶜ cip ci ccm⟩

#print axioms partition
end TwoPoolPartition
