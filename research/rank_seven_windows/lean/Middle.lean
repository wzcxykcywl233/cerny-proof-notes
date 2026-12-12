import TwoTail
import Thirds
import SevenFrontier

/-! A block can have zero weight in the linear escape argument when
the automaton is strongly connected. Adapted from CommonCore.breakCount
and the short fiber collision argument of @neiam00. -/
namespace LongReturns.SplitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow
theorem breakAt {α Q : Type*} [Fintype Q] (m : ℕ) (hm : 0 < m) (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → ℚ) (e : Fin m → Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (q₀ : Q) (nz : f q₀≠0) :
    ∃ v : List α,v.length ≤ Fintype.card Q-1 ∧ (∑ i,f (M.evalFrom (e i) v))≠0 := by
  classical
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let Z : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin m, LinearMap.proj i
  have Z_apply (g : Fin m → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin m, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let orbit (v : List α) := fun q => f (M.evalFrom q v)
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α), w.length ≤ k ∧ x = orbit w}
  have gen (w : List α) {k} (hw : w.length ≤ k) : orbit w ∈ V k :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, hl, rfl⟩
    exact ⟨w, hl.trans h, rfl⟩
  have dim0 : 1 ≤ Module.finrank ℚ (V 0) := by
    let x : V 0 := ⟨orbit [],gen [] le_rfl⟩
    have pos : x ≠ 0 := fun he => nz (congrFun (congrArg Subtype.val he) q₀)
    let _ : Nontrivial (V 0) := ⟨x,0,pos⟩
    exact Module.finrank_pos
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [hm.ne'] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨u, z, hz⟩ := hsync
  obtain ⟨v,hv⟩ := reach z q₀
  let r := u++v
  have reset (q : Q) : M.evalFrom q r=q₀ := by simp [r,DFA.evalFrom_of_append,hz,hv]
  have escape : orbit r ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit,reset,hn,nz] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, hl, rfl⟩
        exact gen (a :: w) (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) : orbit w ∈ V j := by
      induction w with
      | nil => exact gen [] (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r))
  have dim (j : ℕ) (hj : j ≤ d) : 1 + j ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q-1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α), w.length ≤ d ∧ orbit w ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hl, rfl⟩
    exact h w hl
  obtain ⟨w, hw, hbad⟩ := witness
  exact ⟨w,hw.trans dlen,fun h => hbad ((memH _).mpr h)⟩


variable {α Q : Type} [Fintype Q]
abbrev I := Fin 7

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

omit [Fintype Q] in
theorem twoParts (M : DFA α Q) (e : I→Q) (ei : Function.Injective e) (B : ℕ)
    (p : PairIn M 3 B) (U : Finset I) (small : U.card≤3) :
    ∃ X : Finset I, X⊆U ∧ Clique M e B X ∧ Clique M e B (U\X) := by
  have take : ∃ X : Finset I,X⊆U ∧ Clique M e B X ∧ (U\X).card≤1 := by
    by_cases low : U.card≤2
    · obtain ⟨X,xu,xc⟩ := exists_subset_card_eq (show U.card-1≤U.card by omega)
      refine ⟨X,xu,?_,by rw [card_sdiff_of_subset xu,xc];omega⟩
      intro i hi j hj
      have eq := card_le_one.mp (show X.card≤1 by omega) i hi j hj
      rw [eq]
      exact Cheap.refl _ _ _
    have pair : ∃ x∈U,∃ y∈U,x≠y ∧ Cheap M B (e x) (e y) := by
      by_contra! none
      have := hardCap M e ei _ _ p U none
      omega
    obtain ⟨x,hx,y,hy,ne,ed⟩ := pair
    have sub : ({x,y} : Finset I)⊆U := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    refine ⟨{x,y},sub,?_,by rw [card_sdiff_of_subset sub,card_pair ne];omega⟩
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact ed
    · exact Cheap.symm ed
    · exact Cheap.refl _ _ _
  obtain ⟨X,xu,cl,small⟩ := take
  refine ⟨X,xu,cl,?_⟩
  intro i hi j hj
  rw [card_le_one.mp small i hi j hj]
  exact Cheap.refl _ _ _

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
#print axioms pairSign
end LongReturns.SplitWindow
/- The absence of affordable pairs across a cut forces an affine
constraint on the triples for which no pair is affordable. -/
namespace LongReturns.SplitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow
variable {α Q : Type}

theorem relax {M : DFA α Q} {k B C : ℕ} (p : PairIn M k B) (bc : B≤C) : PairIn M k C := by
  intro t ti
  obtain ⟨i,j,ne,w,wl,we⟩ := p t ti
  exact ⟨i,j,ne,w,wl.trans bc,we⟩

theorem inc {M : DFA α Q} {B C : ℕ} {x y : Q} (p : Cheap M B x y) (bc : B≤C) : Cheap M C x y := by
  obtain ⟨w,wl,we⟩ := p
  exact ⟨w,wl.trans bc,we⟩

def Hard (M : DFA α Q) (e : I→Q) (B : ℕ) (X : Finset I) :=
  ∀ x∈X,∀ y∈X,x≠y → ¬Cheap M B (e x) (e y)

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

theorem lone (M : DFA α Q) (e : I→Q) (B : ℕ) (i : I) : Hard M e B {i} := by
  intro x hx y hy ne
  exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

theorem oneSide (M : DFA α Q) (e : I→Q) (ei : Function.Injective e)
    (B : ℕ) (p : PairIn M 4 B) (U : Finset I) (no : ¬Cross M e B U) :
    Clique M e B U ∨ Clique M e B Uᶜ := by
  by_contra! fail
  obtain ⟨X,sx,xc,hx⟩ := double M e B U fail.1
  obtain ⟨Y,sy,yc,hy⟩ := double M e B Uᶜ fail.2
  have bound := apart M e ei B 4 p U no X Y sx sy hx hy
  omega

theorem otherSide (M : DFA α Q) (e : I→Q) (ei : Function.Injective e)
    (B : ℕ) (p : PairIn M 3 B) (U : Finset I) (pos : U.Nonempty) (no : ¬Cross M e B U) :
    Clique M e B Uᶜ := by
  by_contra fail
  obtain ⟨Y,sy,yc,hy⟩ := double M e B Uᶜ fail
  obtain ⟨x,hx⟩ := pos
  have bound := apart M e ei B 3 p U no {x} Y (singleton_subset_iff.mpr hx) sy (lone _ _ _ _) hy
  rw [card_singleton] at bound
  omega

variable [Fintype Q]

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

theorem anchor (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (U : Finset I) (pos : U.Nonempty)
    (cl : Clique M e 64 U)
    (cross : ∀ r∈U,∀ t∈Uᶜ,Cheap M (85+(U.card*Uᶜ.card-1)*6) (e r) (e t)) :
    PairIn M 2 (Fintype.card Q+150) := by
  classical
  intro g _
  refine ⟨0,1,by decide,?_⟩
  let S := univ.filter (fun q => c q∈U)
  have bound : U.card≤S.card := by
    have sub : U ⊆ S.image c := by
      intro i hi
      obtain ⟨q,rfl⟩ := onto i
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  obtain ⟨i,hi⟩ := pos
  obtain ⟨q,rfl⟩ := onto i
  obtain ⟨z,hz⟩ := reach (g 0) q
  obtain ⟨w,out,wl⟩ := FiveWindow.short_exit M (g 0) Sᶜ
    ⟨z,fun h => mem_compl.mp h (by rw [hz];exact mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  have r := (mem_filter.mp (notMem_compl.mp out)).2
  let t := c (M.evalFrom (g 1) w)
  have p : Cheap M (85+(U.card*Uᶜ.card-1)*6) (e (c (M.evalFrom (g 0) w))) (e t) := by
    by_cases h : t∈U
    · exact inc (cl _ r _ h) (by omega)
    · exact cross _ r _ (mem_compl.mpr h)
  obtain ⟨v,vl,eff⟩ := p
  refine ⟨w++a::v,?_,by simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,t] using eff⟩
  have fee : (U.card*Uᶜ.card-1)*6+86 ≤ U.card+150 := by
    have cc := U.card_le_univ
    rw [card_compl,Fintype.card_fin]
    rw [Fintype.card_fin] at cc
    interval_cases hU : U.card <;> decide
  rw [card_compl] at wl
  have sc := S.card_le_univ
  simp only [List.length_append,List.length_cons]
  omega

#print axioms threeCost
#print axioms fill
#print axioms anchor
end LongReturns.SplitWindow
/- Seven labels, two nonempty orbits, and the first singular return
at depth six, seven or eight. -/
namespace LongReturns.SplitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q]

omit [Fintype Q] in
theorem dual (M : DFA α Q) (e : I→Q) (c : Q→I)
    (perm : ∀ u : List α,u.length ≤ 5 → Function.Injective (ret M e c u))
    (U : Finset I)
    (st : Stable (action M e c 5) (fun u => u.val.length≤5) U) :
    Stable (action M e c 5) (fun u => u.val.length≤5) Uᶜ := by
  intro i hi g gl
  exact mem_compl.mpr (fun h => mem_compl.mp hi
    ((OrbitWindow.reflect M e c 5 5 le_rfl perm U st _ gl i).mp h))

theorem smallSide (M : DFA α Q) (e : I→Q) (c : Q→I)
    (perm : ∀ u : List α,u.length ≤ 5 → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c 5) :
    ∃ U : Finset I,U.Nonempty ∧ Uᶜ.Nonempty ∧ U.card≤3 ∧
      Stable (action M e c 5) (fun u => u.val.length≤5) U := by
  obtain ⟨U,pos,neg,st⟩ := OrbitWindow.partition M e c 5 5 miss
  by_cases small : U.card≤3
  · exact ⟨U,pos,neg,small,st⟩
  refine ⟨Uᶜ,neg,by simpa using pos,?_,dual M e c perm U st⟩
  rw [card_compl,Fintype.card_fin]
  omega

theorem cliqueEnd (M : DFA α Q) (hs : M.IsSynchronizing)
    (hi : Fintype.card Q≤21) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (perm : ∀ u : List α,u.length ≤ 5 → Function.Injective (ret M e c u))
    (chain : Two M e c 5 5)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (st : Stable (action M e c 5) (fun u => u.val.length≤5) U)
    (p4 : PairIn M 4 64) (no : ¬Cross M e 64 U) (cl : Clique M e 64 U) :
    PairIn M 3 85 ∧ PairIn M 2 (Fintype.card Q+150) := by
  classical
  have p3 : PairIn M 3 85 :=
    relax (threeCost M hs reach a e c ei onto entry 64 p4 U pos cl no) (by omega)
  refine ⟨p3,?_⟩
  by_cases hit : Cross M e 85 U
  · exact anchor M reach a e c onto entry U pos cl (fill M a e c entry 5 perm chain U pos neg st 85 hit)
  have other := otherSide M e ei 85 p3 U pos hit
  let col (i : I) : Fin 2 := if i∈U then 0 else 1
  have ok (i j : I) (h : col i=col j) : Cheap M 85 (e i) (e j) := by
    by_cases x : i∈U <;> by_cases y : j∈U
    · exact inc (cl _ x _ y) (by decide)
    · simp [col,x,y] at h
    · simp [col,x,y] at h
    · exact other _ (mem_compl.mpr x) _ (mem_compl.mpr y)
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col 85 ok
  exact relax two (by simp only [List.length_singleton];omega)

theorem quoteEnd (M : DFA α Q) (hs : M.IsSynchronizing)
    (hi : Fintype.card Q≤21) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (perm : ∀ u : List α,u.length ≤ 5 → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c 5)
    (p4 : PairIn M 4 64) (p3 : PairIn M 3 94) :
    ∃ B C : ℕ,PairIn M 3 B ∧ PairIn M 2 C ∧ B+C≤Fintype.card Q+235 := by
  have chain := thirds M reach e c 5 5 le_rfl (by rw [Fintype.card_fin];omega) perm
  obtain ⟨U,pos,neg,small,st⟩ := smallSide M e c perm miss
  by_cases hit : Cross M e 64 U
  · have across := fill M a e c entry 5 perm chain U pos neg st 64 hit
    have ub : U.card*Uᶜ.card-1≤11 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    obtain ⟨X,sub,left,right⟩ := twoParts M e ei 130 (relax p3 (by decide)) U small
    have p2 := pairSign M hs reach a e c onto entry 130 U pos X sub left right
      (fun i hi j hj => inc (across i hi j hj) (by omega))
    exact ⟨_,_,p3,p2,by omega⟩
  have both : PairIn M 3 85 ∧ PairIn M 2 (Fintype.card Q+150) := by
    rcases oneSide M e ei _ p4 U hit with left|right
    · exact cliqueEnd M hs hi reach a e c ei onto entry perm chain U pos neg st p4 hit left
    · have no : ¬Cross M e 64 Uᶜ := by
        rintro ⟨x,hx,y,hy,h⟩
        exact hit ⟨y,by simpa using hy,x,hx,Cheap.symm h⟩
      exact cliqueEnd M hs hi reach a e c ei onto entry perm chain Uᶜ neg
        (by simpa using pos) (dual M e c perm U st) p4 no right
  exact ⟨_,_,both.1,both.2,by omega⟩

variable [DecidableEq Q]
private theorem sixImage {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : Fin 7 → Q) (c : Q → Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6 := by
  let s (i : Fin 7) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤6 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset (Fin 7)).card := by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)


theorem middle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (lo : 20≤Fintype.card Q) (hi : Fintype.card Q≤21)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 7 → Q) (c : Q → Fin 7) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    (bad : ¬Function.Injective (ret M e c v)) (vlo : 6≤v.length) (vhi : v.length≤8)
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+379 := by
  let t := a::(v++[a])
  have tl : t.length≤10 := by simp [t];omega
  have r6 : (univ.image (fun q => M.evalFrom q t)).card≤6 :=
    sixImage M a e c entry v bad
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤7 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p6 : PairIn M 6 26 := relax (LowWord.Reuse.start M hs t 6 (by decide) (by omega) r6) (by omega)
  have p5 : PairIn M 5 44 := relax
    (LowWord.Reuse.reuse M hs [a] 5 7 4 (by decide) (by omega) (by decide)
      (by decide) (by decide) rank _ p6) (by rw [List.length_singleton];omega)
  have p4 : PairIn M 4 64 := relax
    (LowWord.Reuse.reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) rank _ p5) (by rw [List.length_singleton];omega)
  have p3 : PairIn M 3 94 := relax
    (LowWord.Reuse.reuse M hs t 3 6 1 (by decide) (by omega) (by decide)
      (by decide) (by decide) r6 _ p4) (by omega)
  obtain ⟨B,C,three,two,paid⟩ := quoteEnd M hs hi reach a e c ei onto entry
    (fun _ h => earlier _ (by omega)) miss p4 p3
  obtain ⟨u,ul,hu⟩ := drop M 6 _ p6 _ r6
  obtain ⟨z,zl,hz⟩ := drop M 5 _ p5 _ hu
  obtain ⟨r,rl,hr⟩ := drop M 4 _ p4 _ hz
  obtain ⟨s,sl,hh⟩ := drop M 3 _ three _ hr
  obtain ⟨p,pl,hp⟩ := drop M 2 _ two _ hh
  refine ⟨t++u++z++r++s++p,sync_of_one M
    (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hp),?_⟩
  simp only [List.length_append]
  omega

#print axioms quoteEnd
#print axioms middle
end LongReturns.SplitWindow
