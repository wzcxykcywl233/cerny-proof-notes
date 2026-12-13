import MatchCore

/-! If every edge can be omitted by a maximum independent set, a vertex
left out of a near-perfect matching has at most two neighbours. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

private theorem vote (X Y Z : Finset I) (a b : I)
    (hX : a∈X ∨ b∈X) (hY : a∈Y ∨ b∈Y) (hZ : a∈Z ∨ b∈Z) :
    a∈(X∩Y)∪(Y∩Z)∪(Z∩X) ∨ b∈(X∩Y)∪(Y∩Z)∪(Z∩X) := by
  simp only [mem_union,mem_inter]
  tauto

set_option maxHeartbeats 2400000 in
theorem atMostTwo (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (k : ℕ) (U : Finset I) (x : I) (hx : x∈U) (uc : U.card=2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : ∀ y∈U,∀ z∈U,y≠z → R y z → ∃ X : Finset I,X⊆U ∧ X.card=k ∧ Independent R X ∧ y∉X ∧ z∉X)
    (A : Finset I) (sub : A⊆U.erase x) (ac : A.card=k)
    (f : A→I) (fi : Function.Injective f) (mate : ∀ i,f i∈U.erase x ∧ f i∉A ∧ R i.val (f i))
    (V : Finset I) (neigh : ∀ y∈V,y∈U.erase x ∧ R x y) : V.card≤2 := by
  classical
  have direct (i : A) : i.val≠f i := fun eq => (mate i).2.1 (eq ▸ i.property)
  have lhs (i : A) := mem_erase.mp (sub i.property)
  have rhs (i : A) := mem_erase.mp (mate i).1
  have base : (univ : Finset A).card=k:=by rw [card_univ,Fintype.card_coe,ac]
  have whole : A ∪ univ.image f=U.erase x := by
    have dis : Disjoint A (univ.image f):=by
      apply disjoint_left.mpr
      intro t h m
      obtain ⟨i,_,rfl⟩:=mem_image.mp m
      exact (mate i).2.1 h
    refine eq_of_subset_of_card_le (union_subset sub (image_subset_iff.mpr (fun i _ => (mate i).1))) ?_
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_erase_of_mem hx,ac,uc,base]
    omega
  let E (i : A) : Finset I:={i.val,f i}
  have pair (i : A) (t : I) : t∈E i ↔ t=i.val ∨ t=f i:=by simp [E]
  have distinct (i j : A) (t : I) (hi : t∈E i) (hj : t∈E j) : i=j:=by
    rcases (pair i t).mp hi with a|a <;> rcases (pair j t).mp hj with b|b
    · exact Subtype.ext (a.symm.trans b)
    · exact ((mate j).2.1 (by rw [←b,a];exact i.property)).elim
    · exact ((mate i).2.1 (by rw [←a,b];exact j.property)).elim
    · exact fi (a.symm.trans b)
  let hits (X : Finset I) : Finset A := univ.filter (fun i => i.val∈X ∨ f i∈X)
  have hit (X : Finset I) (i : A) : i∈hits X ↔ i.val∈X ∨ f i∈X:=by simp [hits]
  have count (X : Finset I) (xs : X⊆U) (one : ∀ i : A,i.val∈X → f i∉X) :
      (X.erase x).card≤(hits X).card:=by
    let pick (i : A) := if i.val∈X then i.val else f i
    have subp : X.erase x ⊆ (hits X).image pick := by
      intro y hy
      obtain ⟨ne,inside⟩:=mem_erase.mp hy
      have sy : y∈U.erase x:=mem_erase.mpr ⟨ne,xs inside⟩
      rw [←whole] at sy
      rcases mem_union.mp sy with a|b
      · exact mem_image.mpr ⟨⟨y,a⟩,(hit X _).mpr (.inl inside),by simp [pick,inside]⟩
      obtain ⟨i,_,rfl⟩:=mem_image.mp b
      have out : i.val∉X:=fun t => one i t inside
      exact mem_image.mpr ⟨i,(hit X i).mpr (.inr inside),by simp [pick,out]⟩
    exact (card_le_card subp).trans card_image_le
  have existsX (i : A) : ∃ X : Finset I,X⊆U ∧ Independent R X ∧ x∈X ∧
      ∀ j : A,j≠i → j.val∈X ∨ f j∈X:=by
    obtain ⟨X,xs,xc,ind,ai,bi⟩:=avoid i.val (lhs i).2 (f i) (rhs i).2 (direct i) (mate i).2.2
    have bound:=count X xs (fun j h t => ind _ (h) _ t (direct j) (mate j).2.2)
    have subh : hits X ⊆ univ.erase i:=by
      intro j hj
      exact mem_erase.mpr ⟨fun eq => ((hit X i).mp (eq ▸ hj)).elim ai bi,mem_univ _⟩
    have size:=card_le_card subh
    rw [card_erase_of_mem (mem_univ _),base] at size
    have pos : 0<k:=by rw [←ac];exact card_pos.mpr ⟨i.val,i.property⟩
    have yes : x∈X:=by
      by_contra no
      rw [erase_eq_of_notMem no] at bound
      omega
    rw [card_erase_of_mem yes] at bound
    have eq : hits X=univ.erase i:=eq_of_subset_of_card_le subh (by
      rw [card_erase_of_mem (mem_univ _),base];omega)
    exact ⟨X,xs,ind,yes,fun j ne => (hit X j).mp (by rw [eq];simp [ne])⟩
  choose X subX indX memX cover using existsX
  let W:=hits V
  have hp (i : A) (hi : i∈W) (j l : A) (ji : j≠i) (li : l≠i) :
      (i.val∈X j ∧ i.val∈X l) ∨ (f i∈X j ∧ f i∈X l) := by
    have a:=cover j i ji.symm
    have b:=cover l i li.symm
    rcases (hit V i).mp hi with p|p
    · have no (w : A) : i.val∉X w := fun h => indX w _ (memX w) _ h (lhs i).1.symm (neigh _ p).2
      exact .inr ⟨a.resolve_left (no j),b.resolve_left (no l)⟩
    · have no (w : A) : f i∉X w := fun h => indX w _ h _ (memX w) (rhs i).1 (sym _ _ (neigh _ p).2)
      exact .inl ⟨a.resolve_right (no j),b.resolve_right (no l)⟩
  have few : W.card≤2:=by
    by_contra! big
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<W.card by omega)
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<(W.erase i).card by rw [card_erase_of_mem hi];omega)
    obtain ⟨l,hl⟩:=card_pos.mp (show 0<((W.erase i).erase j).card by
      rw [card_erase_of_mem hj,card_erase_of_mem hi];omega)
    obtain ⟨ji,mj⟩:=mem_erase.mp hj
    obtain ⟨lj,ll⟩:=mem_erase.mp hl
    obtain ⟨li,ml⟩:=mem_erase.mp ll
    let D := (X i∩X j)∪(X j∩X l)∪(X l∩X i)
    have shape (t : I) : t∈D ↔ (t∈X i ∧ t∈X j) ∨ (t∈X j ∧ t∈X l) ∨ (t∈X l ∧ t∈X i):=by
      simp [D]
    have ds : D⊆U:=by
      intro t ht
      rcases (shape t).mp ht with h|h|h
      · exact subX i h.1
      · exact subX j h.1
      · exact subX l h.1
    have di : Independent R D:=by
      intro a ha b hb ne
      have m:= (shape a).mp ha
      have n:= (shape b).mp hb
      have yes : (a∈X i ∧ b∈X i) ∨ (a∈X j ∧ b∈X j) ∨ (a∈X l ∧ b∈X l):=by tauto
      rcases yes with h|h|h
      · exact indX i _ h.1 _ h.2 ne
      · exact indX j _ h.1 _ h.2 ne
      · exact indX l _ h.1 _ h.2 ne
    have full (r : A) : ∃ z∈E r,z∈D:=by
      suffices r.val∈D ∨ f r∈D from
        this.elim (fun h => ⟨_,(pair r _).mpr (.inl rfl),h⟩) (fun h => ⟨_,(pair r _).mpr (.inr rfl),h⟩)
      by_cases a : r=i
      · subst r
        exact (hp i hi j l ji li).imp (fun h => (shape _).mpr (.inr (.inl h))) (fun h => (shape _).mpr (.inr (.inl h)))
      by_cases b : r=j
      · subst r
        exact (hp j mj l i lj ji.symm).imp (fun h => (shape _).mpr (.inr (.inr h))) (fun h => (shape _).mpr (.inr (.inr h)))
      by_cases c : r=l
      · subst r
        exact (hp l ml i j li.symm lj.symm).imp (fun h => (shape _).mpr (.inl h)) (fun h => (shape _).mpr (.inl h))
      exact vote _ _ _ _ _ (cover i r a) (cover j r b) (cover l r c)
    choose g hg gd using full
    have gi : Function.Injective g := by
      intro m n he
      exact distinct m n _ (hg m) (by rw [he];exact hg n)
    have nx (m : A) : g m≠x := by
      rcases (pair _ _).mp (hg m) with h|h
      · rw [h];exact (lhs m).1
      · rw [h];exact (rhs m).1
    have inside : univ.image g ⊆ D.erase x := image_subset_iff.mpr (fun m _ => mem_erase.mpr ⟨nx m,gd m⟩)
    have xx : x∈D := (shape _).mpr (.inl ⟨memX i,memX j⟩)
    have gt:=card_le_card inside
    rw [card_image_of_injective _ gi,base,card_erase_of_mem xx] at gt
    have sm:=cap D ds di
    have pos:=card_pos.mpr (show D.Nonempty from ⟨x,xx⟩)
    omega
  have su : V⊆U.erase x:=fun y h => (neigh y h).1
  by_cases kle : k≤1
  · have c:=card_le_card su
    rw [card_erase_of_mem hx] at c
    omega
  have no (i : A) (p : i.val∈V) (q : f i∈V) : False := by
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<((univ : Finset A).erase i).card by
      rw [card_erase_of_mem (mem_univ _),base];omega)
    have nz:=(mem_erase.mp hj).1
    rcases cover j i nz.symm with h|h
    · exact indX j _ (memX j) _ h (lhs i).1.symm (neigh _ p).2
    · exact indX j _ (memX j) _ h (rhs i).1.symm (neigh _ q).2
  have bound:=count V (su.trans (erase_subset _ _)) no
  rw [erase_eq_of_notMem (show x∉V from fun h => notMem_erase x U (su h))] at bound
  exact bound.trans few

#print axioms atMostTwo
end LongReturns.Seven56
