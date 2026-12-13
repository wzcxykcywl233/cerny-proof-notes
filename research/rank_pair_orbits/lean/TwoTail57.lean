import TenAcross

/-! Pair cut when the complement of a stable colliding pair has two
orbits. Only the 3-by-6 case requires an additional lemma. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem threeGhost {V : Finset I} (vc : V.card=3) {x y : I}
    (hx : x∈V) (hy : y∈V) (ne : x≠y) :
    ∃ z∈V, V.erase z=({x,y}:Finset I) := by
  have sub : ({x,y}:Finset I)⊆V:=insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<(V\({x,y}:Finset I)).card by
    rw [card_sdiff_of_subset sub,vc,card_pair ne];decide)
  obtain ⟨inV,out⟩:=mem_sdiff.mp hz
  refine ⟨z,inV,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ hu),sub hu⟩
  rw [card_erase_of_mem inV,vc,card_pair ne]

omit [Fintype Q] [DecidableEq Q] in
theorem tripleEdge {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {V : Finset I} (cv : Cell M e c k V) (vc : V.card=3)
    {P T : ℕ} {x y : I} (hx : x∈V) (hy : y∈V) (ne : x≠y)
    (cheap : Cheap M P (e x) (e y)) (cost : P+2*(k+1)≤T) :
    Clique M e T V := by
  obtain ⟨z,hz,ghost⟩:=threeGhost vc hx hy ne
  intro i hi j hj
  by_contra hard
  have ij : i≠j:=fun h => hard (by rw [h];exact Cheap.refl _ _ _)
  obtain ⟨r,hr,hole⟩:=threeGhost vc hi hj ij
  have ir : i≠r:=(mem_erase.mp (show i∈V.erase r by rw [hole];simp)).1
  have jr : j≠r:=(mem_erase.mp (show j∈V.erase r by rw [hole];simp)).1
  let D:=action M e c k
  obtain ⟨v,vh⟩:=cv.2.2.2 r hr z hz
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D r (V.erase z)
    ⟨v,by change (action M e c k).evalFrom r v∉V.erase z;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hz,vc] at wl
  have rz : D.evalFrom r w=z := by
    by_contra no
    exact out (mem_erase.mpr ⟨no,cellWord cv r hr w⟩)
  obtain ⟨f,hf⟩:=GenericHoles.eval_perm D (fun g => perm g.val g.property) w
  have kept (t : I) (ht : t∈V) (tr : t≠r) : D.evalFrom t w=x ∨ D.evalFrom t w=y := by
    have tz : D.evalFrom t w≠z:=by
      rw [←rz,hf,hf]
      exact fun h => tr (f.injective h)
    have mem : D.evalFrom t w∈V.erase z:=mem_erase.mpr ⟨tz,cellWord cv t ht w⟩
    rw [ghost] at mem
    simpa only [mem_insert,mem_singleton] using mem
  apply pushHard entry cost (show w.length≤2 by omega) (show Blocked M e T i j from hard)
  change Cheap M P (e (D.evalFrom i w)) (e (D.evalFrom j w))
  rcases kept i hi ir with p|p <;> rcases kept j hj jr with q|q <;> rw [p,q]
  · exact Cheap.refl _ _ _
  · exact cheap
  · exact cheap.symm
  · exact Cheap.refl _ _ _

omit [Fintype Q] in
theorem tripleCell {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {V : Finset I} (cv : Cell M e c k V) (vc : V.card=3)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+2*(k+1)≤T) :
    Clique M e T V := by
  obtain ⟨col,ok⟩:=OddCycle.pull M e _ _ (OddCycle.fourPaint M P p3) V (by omega)
  have big : (univ:Finset (Fin 2)).card<V.card:=by simp [vc]
  obtain ⟨x,hx,y,hy,ne,eq⟩:=exists_ne_map_eq_of_card_lt_of_maps_to big
    (fun i (_ : i∈V) => mem_univ (col i))
  exact tripleEdge entry perm cv vc hx hy ne (ok x hx y hy eq) cost

set_option maxHeartbeats 2000000 in
theorem twoTail (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (v : List α) (vd : v.length+1≤2*(k+1)) (x y : I) (ne : x≠y)
    (hit : ret M e c v x=ret M e c v y) (st : Invar M e c k ({x,y}:Finset I))
    (A C : Finset I) (ca : Cell M e c k A) (cc : Cell M e c k C)
    (cover : ∀ i,i∈A ∨ i∈C ∨ i∈({x,y}:Finset I)) (size : A.card+C.card=9)
    (P : ℕ) (p3 : PairIn M 3 P) (T : ℕ) (cost : P+10*(k+1)≤T)
    (rest : ∀ U V : Finset I, (U=A ∧ V=C ∨ U=C ∧ V=A) →
      U.card=3 → V.card=6 →
      (∃ i∈U,∃ j∈({x,y}:Finset I), Blocked M e T i j) →
      (∀ i∈V,∀ j∈({x,y}:Finset I), Cheap M T (e i) (e j)) →
      (∃ i∈U,∃ j∈V, Blocked M e T i j) →
      PairIn M 2 (T+Fintype.card Q)) : PairIn M 2 (T+Fintype.card Q) := by
  let B:Finset I:={x,y}
  have bc : B.card=2:=card_pair ne
  have pos : B.Nonempty := card_pos.mp (by omega)
  let f:=ret M e c v
  have same (i : I) (hi : i∈B) : f i=f x := by
    rcases mem_insert.mp hi with h|h
    · rw [h]
    rw [mem_singleton.mp h]
    exact hit.symm
  have cl : Clique M e T B := by
    intro i hi j hj
    apply pushReturn entry v (P:=P) (by omega)
    change Cheap M P (e (f i)) (e (f j))
    rw [same _ hi,same _ hj]
    exact Cheap.refl _ _ _
  let touches (U : Finset I):=∃ i∈U,∃ j∈B,Blocked M e T i j
  have avoid (U : Finset I) (h : ¬touches U) (i : I) (hi : i∈U) (j : I) (hj : j∈B) :
      Cheap M T (e i) (e j) := by
    by_contra no
    exact h ⟨i,hi,j,hj,no⟩
  have meet (U : Finset I) (cu : Cell M e c k U) (small : U.card≤9) (h : touches U) :
      ∀ i∈U,Blocked M e P (f i) (f x) := by
    exact collapseEdge entry hit st cu (by
      have bound:=Nat.mul_le_mul_right (k+1) (show U.card-1≤8 by omega)
      omega) h
  have link (i j : I) (u : Blocked M e P (f i) (f x)) (z : Blocked M e P (f j) (f x)) :
      Cheap M T (e i) (e j) :=
    pushReturn entry v (by omega : P+v.length+1≤T) (common p3 u z)
  have solve (U V : Finset I) (choice : U=A ∧ V=C ∨ U=C ∧ V=A)
      (cu : Cell M e c k U) (cv : Cell M e c k V) (hu : touches U) :
      PairIn M 2 (T+Fintype.card Q) := by
    have all (i : I) : i∈U ∨ i∈V ∨ i∈B := by
      have h:=cover i
      change i∈A ∨ i∈C ∨ i∈B at h
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    have sum : U.card+V.card=9 := by
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have onU:=meet U cu (by omega) hu
    have cheapU : Clique M e T U:=fun i hi j hj => link i j (onU i hi) (onU j hj)
    by_cases hv : touches V
    · have onV:=meet V cv (by omega) hv
      have outside (i : I) (hi : i∉B) : Blocked M e P (f i) (f x) := by
        rcases all i with t|t|t
        · exact onU i t
        · exact onV i t
        · contradiction
      exact finishCut M hs reach a e c onto entry T B cl
        (fun i hi j hj => link i j (outside i hi) (outside j hj))
    have vb:=avoid V hv
    by_cases cross : ∃ i∈U,∃ j∈V,Blocked M e T i j
    · obtain ⟨_,good⟩:=amounts _ _ (card_pos.mpr cu.1) (card_pos.mpr cv.1) sum
      by_cases except : U.card=3 ∧ V.card=6
      · exact rest U V choice except.1 except.2 hu vb cross
      have cheapV : Clique M e T V := by
        rcases good with cop|bad
        · exact tenAcross entry perm cu cv cop sum p3 cost cross
        rcases bad with ⟨u3,v6⟩|⟨_,v3⟩
        · exact False.elim (except ⟨u3,v6⟩)
        exact tripleCell entry perm cv v3 p3 (by omega)
      apply finishCut M hs reach a e c onto entry T U cheapU
      intro i hi j hj
      rcases (all i).resolve_left hi with a|a <;> rcases (all j).resolve_left hj with b|b
      · exact cheapV i a j b
      · exact vb i a j b
      · exact (vb j b i a).symm
      · exact cl i a j b
    have sub : U⊆U∪B := subset_union_left
    apply pairSign M hs reach a e c onto entry T (U∪B) (cu.1.mono sub) U sub cheapU
    · intro i hi j hj
      have lift (t : I) (ht : t∈(U∪B)\U) : t∈B :=
        (mem_union.mp (mem_sdiff.mp ht).1).resolve_left (mem_sdiff.mp ht).2
      exact cl i (lift i hi) j (lift j hj)
    intro i hi j hj
    have outside:=mem_compl.mp hj
    have jv : j∈V := by
      rcases all j with t|t|t
      · exact (outside (sub t)).elim
      · exact t
      exact (outside (mem_union_right _ t)).elim
    rcases mem_union.mp hi with ui|bi
    · by_contra no
      exact cross ⟨i,ui,j,jv,no⟩
    exact (vb j jv i bi).symm
  by_cases left : touches A
  · exact solve A C (.inl ⟨rfl,rfl⟩) ca cc left
  by_cases right : touches C
  · exact solve C A (.inr ⟨rfl,rfl⟩) cc ca right
  apply pairSign M hs reach a e c onto entry T B pos B (by rfl) cl
  · intro i hi
    exact ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1).elim
  intro i hi j hj
  rcases cover j with h|h|h
  · exact (avoid A left j h i hi).symm
  · exact (avoid C right j h i hi).symm
  exact cl i hi j h

#print axioms tripleEdge
#print axioms tripleCell
#print axioms twoTail
end LongReturns.Window57
