import ElevenPrime
import OddCycle
import Middle

/-! Eleven labels with a short one- or two-orbit window. The affine
arguments and the product-action estimate are adapted from Middle.lean.
For the cut without a cheap edge, a cheaper triple price pays for the
remaining odd-cycle terms. -/
namespace LongReturns.SplitEleven
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow
open SplitWindow (breakAt inc relax)
variable {α Q : Type} [Fintype Q]
abbrev I := Fin 11

theorem affine (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (B k : ℕ) (kp : 0<k) (f : I→ℚ) (nz : ∃ i,f i≠0)
    (zero : ∀ g : Fin k→I,(∀ i j,i≠j → ¬Cheap M B (e (g i)) (e (g j))) →
      ∑ i, f (g i)=0) : PairIn M k (B+Fintype.card Q) := by
  intro t _
  obtain ⟨i,hi⟩ := nz
  obtain ⟨q,rfl⟩ := onto i
  obtain ⟨w,wl,bad⟩ := breakAt k kp M hs (f ∘ c) t reach q hi
  let g (i : Fin k) := c (M.evalFrom (t i) w)
  have pos : 0<Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  by_contra fail
  apply bad
  apply zero g
  rintro i j ne ⟨z,zl,eff⟩
  apply fail
  exact ⟨i,j,ne,w++a::z,by simp;omega,
    by simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,g] using eff⟩

def Clique (M : DFA α Q) (e : I→Q) (B : ℕ) (W : Finset I) :=
  ∀ x∈W,∀ y∈W,Cheap M B (e x) (e y)

def Cross (M : DFA α Q) (e : I→Q) (B : ℕ) (W : Finset I) :=
  ∃ x∈W,∃ y∈Wᶜ,Cheap M B (e x) (e y)

omit [Fintype Q] in
theorem hardCap (M : DFA α Q) (e : I→Q) (ei : Function.Injective e) (B k : ℕ)
    (p : PairIn M k B) (W : Finset I)
    (h : ∀ x∈W,∀ y∈W,x≠y → ¬Cheap M B (e x) (e y)) : W.card < k := by
  by_contra! large
  obtain ⟨T,s,tc⟩ := exists_subset_card_eq large
  let m : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,tc])
  obtain ⟨x,y,ne,ed⟩ := p (fun i => e (m.symm i).val)
    (fun _ _ h => m.symm.injective (Subtype.ext (ei h)))
  exact h _ (s (m.symm x).property) _ (s (m.symm y).property)
    (fun eq => ne (m.symm.injective (Subtype.ext eq))) ed

theorem pairSign (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (B : ℕ) (U : Finset I) (pos : U.Nonempty)
    (X : Finset I) (sub : X⊆U) (left : Clique M e B X) (right : Clique M e B (U\X))
    (cross : ∀ x∈U,∀ y∈Uᶜ,Cheap M B (e x) (e y)) : PairIn M 2 (B+Fintype.card Q) := by
  let f (i : I) : ℚ := if i∈X then 1 else if i∈U then -1 else 0
  obtain ⟨u,hu⟩ := pos
  apply affine M hs reach a e c onto entry B 2 (by decide) f ⟨u,by simp [f,hu];split <;> norm_num⟩
  intro g hard
  rw [Fin.sum_univ_two]
  have no := hard 0 1 (by decide)
  by_cases x : g 0∈U <;> by_cases y : g 1∈U
  · by_cases i : g 0∈X <;> by_cases j : g 1∈X
    · exact (no (left _ i _ j)).elim
    · simp [f,i,j,y]
    · simp [f,i,j,x]
    · exact (no (right _ (mem_sdiff.mpr ⟨x,i⟩) _ (mem_sdiff.mpr ⟨y,j⟩))).elim
  · exact (no (cross _ x _ (mem_compl.mpr y))).elim
  · exact (no (Cheap.symm (cross _ y _ (mem_compl.mpr x)))).elim
  · have l : g 0∉X := fun h => x (sub h)
    have r : g 1∉X := fun h => y (sub h)
    simp [f,l,r,x,y]

def Hard (M : DFA α Q) (e : I→Q) (B : ℕ) (X : Finset I) :=
  ∀ x∈X,∀ y∈X,x≠y → ¬Cheap M B (e x) (e y)

omit [Fintype Q] in
theorem apart (M : DFA α Q) (e : I→Q) (ei : Function.Injective e)
    (B k : ℕ) (p : PairIn M k B) (U : Finset I) (no : ¬Cross M e B U)
    (X Y : Finset I) (sx : X⊆U) (sy : Y⊆Uᶜ) (hx : Hard M e B X) (hy : Hard M e B Y) :
    X.card + Y.card < k := by
  have d : Disjoint X Y := disjoint_left.mpr (fun _ x y => mem_compl.mp (sy y) (sx x))
  rw [←card_union_of_disjoint d]
  apply hardCap M e ei _ _ p
  intro x h y t ne
  rcases mem_union.mp h with a|a <;> rcases mem_union.mp t with b|b
  · exact hx _ a _ b ne
  · exact fun ed => no ⟨x,sx a,y,sy b,ed⟩
  · exact fun ed => no ⟨y,sx b,x,sy a,Cheap.symm ed⟩
  · exact hy _ a _ b ne

omit [Fintype Q] in
theorem double (M : DFA α Q) (e : I→Q) (B : ℕ) (U : Finset I) (bad : ¬Clique M e B U) :
    ∃ X : Finset I, X ⊆ U ∧ X.card=2 ∧ Hard M e B X := by
  unfold Clique at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,no⟩ := bad
  have xy : x≠y := fun h => no (by rw [h];exact Cheap.refl _ _ _)
  refine ⟨{x,y},insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,card_pair xy,?_⟩
  intro i hi j hj ne
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (ne rfl).elim
  · exact no
  · exact fun h => no (Cheap.symm h)
  · exact (ne rfl).elim

omit [Fintype Q] in
theorem lone (M : DFA α Q) (e : I→Q) (B : ℕ) (i : I) : Hard M e B {i} := by
  intro x hx y hy ne
  exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

omit [Fintype Q] in
theorem oneSide (M : DFA α Q) (e : I→Q) (ei : Function.Injective e)
    (B : ℕ) (p : PairIn M 4 B) (U : Finset I) (no : ¬Cross M e B U) :
    Clique M e B U ∨ Clique M e B Uᶜ := by
  by_contra! fail
  obtain ⟨X,sx,xc,hx⟩ := double M e B U fail.1
  obtain ⟨Y,sy,yc,hy⟩ := double M e B Uᶜ fail.2
  have bound := apart M e ei B 4 p U no X Y sx sy hx hy
  omega

theorem threeCost (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (B : ℕ) (p : PairIn M 4 B) (U : Finset I) (pos : U.Nonempty)
    (cl : Clique M e B U) (no : ¬Cross M e B U) : PairIn M 3 (B+Fintype.card Q) := by
  let f (i : I) : ℚ := if i∈U then 2 else -1
  obtain ⟨x,hx⟩ := pos
  apply affine M hs reach a e c onto entry B 3 (by decide) f ⟨x,by simp [f,hx]⟩
  intro g hard
  have gi : Function.Injective g := by
    intro i j eq
    by_contra ne
    exact hard i j ne (by rw [eq];exact Cheap.refl _ _ _)
  have some : ∃ i,g i∈U := by
    by_contra! none
    let Y := univ.image g
    have sy : Y⊆Uᶜ := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr (none j)
    have hy : Hard M e B Y := by
      intro i hi j hj ne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      exact hard a b (fun h => ne (congrArg g h))
    have bound := apart M e ei B 4 p U no {x} Y (singleton_subset_iff.mpr hx) sy (lone _ _ _ _) hy
    simp [Y,card_image_of_injective _ gi] at bound
  obtain ⟨j,hj⟩ := some
  have eq (i : Fin 3) : g i∈U ↔ i=j := by
    refine ⟨fun hu => ?_,fun h => h.symm ▸ hj⟩
    by_contra ne
    exact hard i j ne (cl _ hu _ hj)
  have form (i : Fin 3) : f (g i) = (if i=j then (3:ℚ) else 0)-1 := by
    unfold f
    simp only [eq]
    split <;> norm_num
  simp [form,sum_sub_distrib]

omit [Fintype Q] in
theorem fill (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (chain : Two M e c k k)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (stable : Stable (action M e c k) (fun u => u.val.length≤k) U)
    (B : ℕ) (hit : Cross M e B U) :
    ∀ r∈U,∀ t∈Uᶜ,Cheap M (B+(U.card*Uᶜ.card-1)*(k+1)) (e r) (e t) := by
  classical
  let l := k
  have lk : l≤k := le_rfl
  let D := action M e c l
  have short (W : Finset I) (s : Stable (action M e c k) (fun u => u.val.length≤l) W) :
      ∀ i∈W,∀ g,D.step i g∈W := fun i hi g => s i hi ⟨g.val,g.property.trans lk⟩ g.property
  have inside (W : Finset I) (proper : W≠univ)
      (s : Stable (action M e c k) (fun u => u.val.length≤l) W) :
      ∀ i∈W,∀ j∈W,∃ w : List (Letter α l),D.evalFrom i w=j := by
    intro i hi j hj
    let X := univ.filter (fun t => ∃ w : List (Letter α l),D.evalFrom i w=t)
    have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
    have sub : X⊆W := by
      intro t ht
      obtain ⟨w,rfl⟩ := (mem_filter.mp ht).2
      clear ht
      induction w using List.reverseRecOn with
      | nil => exact hi
      | append_singleton w g ih => rw [DFA.evalFrom_of_append];exact short W s _ ih g
    have st : Stable (action M e c k) (fun u => u.val.length≤l) X := by
      intro t ht g gl
      obtain ⟨w,rfl⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,w++[⟨g.val,gl⟩],by rw [DFA.evalFrom_of_append];rfl⟩
    have eq : X=W := by
      by_contra bad
      exact chain X W ⟨i,xi⟩ (ssubset_of_subset_of_ne sub bad) proper st s
    exact (mem_filter.mp (show j∈X by rw [eq]; exact hj)).2
  have dual : Stable (action M e c k) (fun u => u.val.length≤l) Uᶜ := by
    intro i hi g gl
    apply mem_compl.mpr
    exact fun h => mem_compl.mp hi
      ((reflect M e c l k lk (fun _ d => perm _ (d.trans lk)) U stable _ gl i).mp h)
  have up : U≠univ := by
    obtain ⟨i,hi⟩ := neg
    exact fun h => mem_compl.mp hi (by rw [h];exact mem_univ _)
  have vp : Uᶜ≠univ := by
    obtain ⟨i,hi⟩ := pos
    exact fun h => mem_compl.mp (show i∈Uᶜ by rw [h];exact mem_univ _) hi
  have cop : Nat.Coprime U.card Uᶜ.card := by
    rw [card_compl,Nat.coprime_sub_self_right U.card_le_univ]
    exact (Nat.coprime_of_lt_prime (card_pos.mpr pos).ne'
      (lt_of_le_of_ne U.card_le_univ (fun h => up (eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,h])))) (by decide)).symm
  obtain ⟨p,ph,q,qh,edge⟩ := hit
  intro r rh t th
  obtain ⟨w,wl,u,v⟩ := productOrbit D U Uᶜ cop
    (fun g => perm g.val (g.property.trans lk)) (short _ stable) (short _ dual)
    (inside _ up stable) (inside _ vp dual) r rh t th p ph q qh
  obtain ⟨z,zl,ze⟩ := pullEdge M a e c entry l w B r t
    (by change Cheap M _ (e (D.evalFrom r w)) (e (D.evalFrom t w));rw [u,v];exact edge)
  exact ⟨z,zl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _),ze⟩

omit [Fintype Q] in
theorem dual (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (U : Finset I)
    (st : Stable (action M e c k) (fun u => u.val.length≤k) U) :
    Stable (action M e c k) (fun u => u.val.length≤k) Uᶜ := by
  intro i hi g gl
  exact mem_compl.mpr (fun h => mem_compl.mp hi
    ((OrbitWindow.reflect M e c k k le_rfl perm U st _ gl i).mp h))

theorem smallSide (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) :
    ∃ U : Finset I,U.Nonempty ∧ Uᶜ.Nonempty ∧ U.card≤5 ∧
      Stable (action M e c k) (fun u => u.val.length≤k) U := by
  obtain ⟨U,pos,neg,st⟩ := OrbitWindow.partition M e c k k miss
  by_cases small : U.card≤5
  · exact ⟨U,pos,neg,small,st⟩
  refine ⟨Uᶜ,neg,by simpa using pos,?_,dual M e c k perm U st⟩
  rw [card_compl,Fintype.card_fin]
  omega


variable [DecidableEq Q]

theorem quotePair (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) (third : Fintype.card Q<11+3*k)
    (x : List α) (rx : (univ.image (fun q => M.evalFrom q x)).card≤10) (ge : 11≤Fintype.card Q)
    (B C D E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p4 : PairIn M 4 D) (p7 : PairIn M 7 E) (p9 : PairIn M 9 F)
    (cross : D+29*(k+1)≤B+C) (room : D+Fintype.card Q+E+F+x.length≤B+1) :
    PairIn M 2 (B+C+Fintype.card Q) := by
  have chain:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];exact third) perm
  obtain ⟨U,pos,neg,small,st⟩:=smallSide M e c k perm miss
  by_cases hit : Cross M e D U
  · have across:=fill M a e c entry k perm chain U pos neg st _ hit
    have ub : U.card*Uᶜ.card-1≤29 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    have paint:=OddCycle.pull M e _ _ (OddCycle.sixPaint M B C p3 p5)
    obtain ⟨col,ok⟩:=paint U (by omega)
    let X:=U.filter (fun i => col i=0)
    have sub : X⊆U:=filter_subset _ _
    apply pairSign M hs reach a e c onto entry (B+C) U pos X sub
    · intro i hi j hj
      exact ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · intro i hi j hj
      obtain ⟨a,b⟩:=mem_sdiff.mp hi
      obtain ⟨c,d⟩:=mem_sdiff.mp hj
      have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
      have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
      exact ok i a j c (by omega)
    · intro i hi j hj
      exact inc (across i hi j hj) ((Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) D).trans cross)
  have better : PairIn M 3 (D+Fintype.card Q) := by
    rcases oneSide M e ei D p4 U hit with left|right
    · exact threeCost M hs reach a e c ei onto entry D p4 U pos left hit
    have no : ¬Cross M e D Uᶜ := by
      rintro ⟨u,hu,v,hv,h⟩
      exact hit ⟨v,by simpa using hv,u,hu,h.symm⟩
    exact threeCost M hs reach a e c ei onto entry D p4 Uᶜ neg right no
  exact relax (OddCycle.ten M hs (by omega) x rx _ _ _ _ better p5 p7 p9) (by omega)

#print axioms quotePair
end LongReturns.SplitEleven
