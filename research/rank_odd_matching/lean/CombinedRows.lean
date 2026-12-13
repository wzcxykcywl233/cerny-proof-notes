import FreshRow

/-! Rows of the original DFA. An extra family of differences can grow
in a second disjoint pool during the initial part of a search. -/
namespace LongReturns.Row56
open Finset Module
variable {α Q I : Type}

abbrev D (Q : Type) := (Q → ℚ) →ₗ[ℚ] ℚ

noncomputable def moved (M : DFA α Q) (R : D Q) (w : List α) : D Q :=
  R.comp (LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w))

theorem app (M : DFA α Q) (R : D Q) (w : List α) (f : Q → ℚ) :
    moved M R w f=R (fun q => f (M.evalFrom q w)) := rfl

theorem cat (M : DFA α Q) (R : D Q) (u v : List α) :
    moved M R (u++v)=moved M (moved M R u) v := by
  ext f
  simp only [app,DFA.evalFrom_of_append]

noncomputable def W (M : DFA α Q) (R : D Q) (i : ℕ) : Submodule ℚ (D Q) :=
  Submodule.span ℚ {x | ∃ (w : List α),w.length≤ i ∧ x=moved M R w}

theorem gen (M : DFA α Q) (R : D Q) {i : ℕ} (w : List α) (le : w.length≤ i) :
    moved M R w ∈ W M R i := Submodule.subset_span ⟨w,le,rfl⟩

theorem mono (M : DFA α Q) (R : D Q) {i j : ℕ} (h : i ≤ j) : W M R i ≤ W M R j := by
  apply Submodule.span_mono
  rintro _ ⟨w,wl,rfl⟩
  exact ⟨w,wl.trans h,rfl⟩

noncomputable def test (f : Q→ℚ) : D Q →ₗ[ℚ] ℚ :=
  {toFun := fun R => R f
   map_add' := by intros;rfl
   map_smul' := by intros;rfl}

theorem onSpace (M : DFA α Q) (R : D Q) (i : ℕ) (f : Q→ℚ)
    (vanish : ∀ w : List α,w.length≤ i → moved M R w f=0) :
    W M R i ≤ LinearMap.ker (test f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,h,rfl⟩
  exact vanish w h

theorem push (M : DFA α Q) {R Z : D Q} {i : ℕ} (h : Z∈W M R i) (a : α) :
    moved M Z [a]∈W M R (i+1) := by
  let T : D Q →ₗ[ℚ] D Q :=
    { toFun := fun x => moved M x [a]
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have incl : (W M R i).map T ≤ W M R (i+1) := by
    rw [W,Submodule.map_span_le]
    rintro _ ⟨w,hl,rfl⟩
    change moved M (moved M R w) [a]∈_
    rw [←cat]
    exact gen M R _ (by simp;omega)
  exact incl ⟨Z,h,rfl⟩

variable [Fintype Q]

theorem growing (M : DFA α Q) (R : D Q) (k L d : ℕ) (kl : k≤L)
    (init : d≤finrank ℚ (W M R k)) (H : Submodule ℚ (D Q))
    (low : W M R L ≤ H) (u : List α) (exitH : moved M R u ∉ H) :
    d+(L-k)≤ finrank ℚ H := by
  have bound (i : ℕ) (lo : k≤ i) (hi : i ≤ L) : d+(i-k) ≤ finrank ℚ (W M R i) := by
    induction i,lo using Nat.le_induction with
    | base => simpa using init
    | succ i ki ih =>
      have le := ih (by omega)
      have gt : W M R i < W M R (i+1) := by
        refine lt_of_le_of_ne (mono M R (by omega)) ?_
        intro eq
        have all (w : List α) : moved M R w∈W M R i := by
          induction w using List.reverseRecOn with
          | nil => exact gen M R _ (by simp)
          | append_singleton w a hw =>
            rw [cat,eq]
            exact push M hw a
        exact exitH (low ((mono M R (by omega : i ≤ L)) (all u)))
      have more := Submodule.finrank_lt_finrank_of_lt gt
      omega
  exact (bound L kl le_rfl).trans (Submodule.finrank_mono low)

theorem lower (M : DFA α Q) (R : D Q) (k : ℕ) (V : Submodule ℚ (D Q))
    (new : ∀ i,i ≤ k → ∃ f : Q→ℚ, V ≤ LinearMap.ker (test f) ∧
      (∀ v : List α,v.length< i → moved M R v f=0) ∧
      ∃ w : List α,w.length≤ i ∧ moved M R w f≠0) :
    finrank ℚ V+k+1≤finrank ℚ ↥(V ⊔ W M R k) := by
  have grow (i : ℕ) (ik : i ≤ k) (T : Submodule ℚ (D Q)) (sub : T ≤ V ⊔ W M R i)
      (low : ∀ f : Q→ℚ,V ≤ LinearMap.ker (test f) →
        (∀ v : List α,v.length< i → moved M R v f=0) → T ≤ LinearMap.ker (test f)) :
      finrank ℚ T < finrank ℚ ↥(V ⊔ W M R i) := by
    obtain ⟨f,z,prev,w,h,fail⟩:=new i ik
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne sub ?_
    intro eq
    have hit : moved M R w ∈ T:=by rw [eq]; exact (show W M R i ≤ V ⊔ W M R i from le_sup_right) (gen M R w h)
    exact fail (low f z prev hit)
  have claim (i : ℕ) (h : i ≤ k) : finrank ℚ V+i+1≤finrank ℚ ↥(V ⊔ W M R i) := by
    induction i with
    | zero => exact grow 0 h V le_sup_left (fun _ z _ => z)
    | succ i ih =>
      have less:=ih (by omega)
      have more:=grow (i+1) h (V ⊔ W M R i) (sup_le_sup_left (mono M R (by omega)) V)
        (fun f z vanish => sup_le z (onSpace M R i f (fun w wl => vanish w (by omega))))
      omega
  exact claim k le_rfl

#print axioms lower
#print axioms growing
end LongReturns.Row56

/- Independent colour equations on distinguished singleton labels. -/
namespace LongReturns.Row56
open Finset Module
variable {α Q I : Type} [DecidableEq I]

noncomputable def point (q : Q) : D Q:= LinearMap.proj q

noncomputable def block (e : I→Q) (X : Finset I) : D Q :=
  ∑ i∈X, point (e i)

omit [DecidableEq I] in
theorem blockValue (M : DFA α Q) (e : I→Q) (X : Finset I) (w : List α) (f : Q→ℚ) :
    moved M (block e X) w f=∑ i∈X,f (M.evalFrom (e i) w) := by
  rw [app,block,LinearMap.sum_apply]
  rfl

noncomputable def weights (c : Q→I) (m : ℕ) (j : I) (q : Q) : ℚ :=
  (if c q=j then (m:ℚ) else 0)-1

noncomputable def colour (c : Q→I) (m : ℕ) (S : Finset I) : D Q →ₗ[ℚ] (S→ℚ) :=
  LinearMap.pi (fun i : S => test (weights c m i.val))

theorem ontoColours (c : Q→I) (onto : Function.Surjective c) (m : ℕ) (lo : 0< m)
    (S : Finset I) (miss : ∃ i,i∉S) : Function.Surjective (colour c m S) := by
  classical
  obtain ⟨a,ha⟩:=miss
  choose e he using onto
  intro f
  let Y (i : S) : D Q := point (e i.val) - point (e a)
  refine ⟨∑ i : S,(f i / (m:ℚ)) • Y i,?_⟩
  funext j
  change (∑ i : S,(f i / (m:ℚ)) • Y i) (weights c m j.val)=f j
  have ne : a≠j.val := fun eq => ha (eq.symm ▸ j.property)
  have val (i : S) : Y i (weights c m j.val)=if i=j then (m:ℚ) else 0 := by
    change weights c m j.val (e i.val)-weights c m j.val (e a)=_
    simp [weights,he,ne]
  have nz : (m:ℚ)≠0 := by exact_mod_cast lo.ne'
  rw [LinearMap.sum_apply]
  simp [LinearMap.smul_apply,val,smul_eq_mul,mul_ite,nz]

theorem counts [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (S X : Finset I) (pos : S.Nonempty) (miss : ∃ i,i∉S) (lo : 2≤X.card)
    (k L d : ℕ) (kl : k≤L)
    (initial : d≤finrank ℚ (W M (block e X) k))
    (all : ∀ w : List α,w.length≤L →
      let f := fun i => c (M.evalFrom (e i) w)
      Set.InjOn f (X : Set I) ∧ S⊆X.image f) :
    d+(L-k)+S.card≤Fintype.card Q := by
  let A:=colour c X.card S
  have zero : W M (block e X) L ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    change A (moved M (block e X) w)=0
    funext j
    change moved M (block e X) w (weights c X.card j.val)=0
    let f := fun i => c (M.evalFrom (e i) w)
    obtain ⟨hi,sub⟩:=all w wl
    obtain ⟨x,hx,eq⟩:=mem_image.mp (sub j.property)
    have hit (i : I) (h : i∈X) :
        weights c X.card j.val (M.evalFrom (e i) w)=(if i=x then (X.card:ℚ) else 0)-1 := by
      have p : f i=j.val ↔ i=x := ⟨fun a => hi h hx (a.trans eq.symm),fun a => a.symm ▸ eq⟩
      change (if f i=j.val then (X.card:ℚ) else 0)-1=_
      simp only [p]
    rw [blockValue,sum_congr rfl hit]
    simp [sum_sub_distrib,hx]
  obtain ⟨w,q,ok⟩:=hs
  obtain ⟨j,hj⟩:=pos
  have escaped : moved M (block e X) w ∉ A.ker := by
    intro h
    have z:=congrFun (LinearMap.mem_ker.mp h) ⟨j,hj⟩
    change moved M (block e X) w (weights c X.card j)=0 at z
    have n : (2:ℚ)≤X.card:=by exact_mod_cast lo
    have nz : weights c X.card j q≠0:=by unfold weights;split <;> linarith
    have non : (X.card:ℚ)≠0:=by linarith
    simp [blockValue,ok,nz,non] at z
  have low:=growing M _ k L d kl initial A.ker zero w escaped
  have add:=A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (ontoColours c onto _ (by omega) _ miss),finrank_top,
    finrank_pi,Fintype.card_coe] at add
  have dim : finrank ℚ (D Q) = Fintype.card Q := by
    unfold D
    rw [Module.finrank_linearMap]
    simp
  omega

#print axioms counts
end LongReturns.Row56

/- Two lanes of growth for an invariant pair and its complement. -/
namespace LongReturns.Row56
open Finset Module SaturatedRows
variable {α Q I : Type} [DecidableEq I]

theorem difference (M : DFA α Q) (e : I→Q) (x y : I) (S : Finset I)
    (_xo : x∉S) (yo : y∉S) (T : List α) (p : I→I) (inj : Function.Injective p)
    (into : ∀ i∈S,p i∈S) (step : ∀ i,M.evalFrom (e i) T=e (p i)) (swap : p y=x)
    (k : ℕ) (tk : T.length≤k) :
    W M (point (e y) - point (e x)) (k-T.length)
    ≤ W M (block e (insert y S)) k := by
  let X := insert y S
  let R:=block e X
  have eq : point (e y) - point (e x) = R - moved M R T := by
    have full : S.image p=S :=
      eq_of_subset_of_card_le (image_subset_iff.mpr into) (by rw [card_image_of_injective _ inj])
    ext f
    have s : ∑ i∈S,f (e (p i)) = ∑ i∈S,f (e i) := by
      calc
        _ = ∑ i∈S.image p,f (e i) := (sum_image inj.injOn).symm
        _ = _ := by rw [full]
    change f (e y) - f (e x) = moved M (block e (insert y S)) [] f -
      moved M (block e (insert y S)) T f
    simp only [blockValue,step,sum_insert yo,DFA.evalFrom_nil,swap,s]
    ring
  rw [eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,wl,rfl⟩
  have id : moved M (R-moved M R T) w = moved M R w - moved M R (T++w) := by rw [cat];rfl
  rw [id]
  exact Submodule.sub_mem _ (gen M R _ (by omega)) (gen M R _ (by rw [List.length_append];omega))

variable [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1000000 in
theorem doubleGrowth (M : DFA α Q) (reach : ∀ a b : Q,∃ w : List α,M.evalFrom a w=b)
    (e : I→Q) (c : Q→I) (x y : I) (xy : x≠y)
    (S : Finset I) (pos : S.Nonempty) (xo : x∉S) (yo : y∉S)
    (k : ℕ) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (inv : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈S ↔ i∈S)
    (T : List α) (tk : T.length≤k) (p : I→I) (inj : Function.Injective p)
    (into : ∀ i∈S,p i∈S) (step : ∀ i,M.evalFrom (e i) T=e (p i)) (swap : p y=x) :
    k-T.length+1+k+1≤finrank ℚ (W M (block e (insert y S)) k) := by
  let B : Finset I:={x,y}
  have outside (a : I) (ha : a∈B) : a∉S := by
    rcases mem_insert.mp ha with rfl|eq
    · exact xo
    · rwa [mem_singleton.mp eq]
  obtain ⟨z,hz⟩:=pos
  let Dxy : D Q:=point (e y)-point (e x)
  let V:=W M Dxy (k-T.length)
  have inside:=difference M e x y S xo yo T p inj into step swap k tk
  have ds (w : List α) (f : Q→ℚ) :
      moved M Dxy w f=f (M.evalFrom (e y) w)-f (M.evalFrom (e x) w) := rfl
  have ex (i : ℕ) (hi : i ≤ k) (b : I) (hb : b∉S)
      (u : List α) (ul : u.length≤ i) (a : I) (ha : a∈S)
      (w : List α) (wl : w.length≤k) : M.evalFrom (e b) u≠M.evalFrom (e a) w := by
    intro eq
    have same : ret M e c u b=ret M e c w a :=congrArg c eq
    exact hb ((inv u (by omega) b).mp (same.symm ▸ (inv w wl a).mpr ha))
  have first : k-T.length+1 ≤ finrank ℚ V := by
    suffices low : finrank ℚ (⊥ : Submodule ℚ (D Q))+(k-T.length)+1 ≤
        finrank ℚ ↥((⊥ : Submodule ℚ (D Q)) ⊔ V) by
      rw [bot_sup_eq] at low
      omega
    apply lower
    intro i hi
    obtain ⟨a,ha,w,wl,prior⟩:=fresh M reach e B ⟨x,mem_insert_self _ _⟩ i
      ⟨e z,fun b hb u ul => ex i (by omega) b (outside b hb) u ul.le z hz [] (by simp)⟩
    let q:=M.evalFrom (e a) w
    let f (r : Q) : ℚ:=if r=q then 1 else 0
    refine ⟨f,bot_le,?_,w,wl,?_⟩
    · intro v vl
      have h1 : M.evalFrom (e x) v≠q := prior x (by simp [B]) v vl
      have h2 : M.evalFrom (e y) v≠q := prior y (by simp [B]) v vl
      simp [ds,f,h1,h2]
    · have ne : M.evalFrom (e x) w≠M.evalFrom (e y) w :=
        fun eq => xy (perm w (by omega) (congrArg c eq))
      rcases mem_insert.mp ha with e1|e2
      · simp [ds,f,q,e1,ne.symm]
      · simp [ds,f,q,mem_singleton.mp e2,ne]
  have second : finrank ℚ V+k+1 ≤ finrank ℚ ↥(V ⊔ W M (block e (insert y S)) k) := by
    apply lower
    intro i hi
    obtain ⟨a,ha,w,wl,prior⟩:=fresh M reach e S ⟨z,hz⟩ i
      ⟨e x,fun b hb u ul => (ex i hi x xo [] (by simp) b hb u (by omega)).symm⟩
    let q:=M.evalFrom (e a) w
    let f (r : Q) : ℚ:=if r=q then 1 else 0
    have fx (u : List α) (h : u.length≤k) (b : I) (hb : b∉S) : f (M.evalFrom (e b) u)=0 := by
      exact if_neg (ex k le_rfl b hb u h a ha w (by omega))
    refine ⟨f,?_,?_,w,wl,?_⟩
    · apply onSpace
      intro u hu
      rw [ds,fx u (by omega) y yo,fx u (by omega) x xo,sub_self]
    · intro u hu
      rw [blockValue,sum_insert yo,fx u (by omega) y yo,zero_add]
      exact sum_eq_zero (fun b hb => if_neg (prior b hb u hu))
    · rw [blockValue,sum_insert yo,fx w (by omega) y yo,zero_add]
      have form (b : I) : f (M.evalFrom (e b) w)=(if b=a then 1 else 0 : ℚ) := by
        have iff : M.evalFrom (e b) w=q ↔ b=a :=
          ⟨fun eq => perm w (by omega) (congrArg c eq),fun eq => eq.symm ▸ rfl⟩
        simp [f,iff]
      simp [form,ha]
  have incl : V≤W M (block e (insert y S)) k:=inside
  rw [sup_eq_right.mpr incl] at second
  omega

#print axioms doubleGrowth
end LongReturns.Row56
