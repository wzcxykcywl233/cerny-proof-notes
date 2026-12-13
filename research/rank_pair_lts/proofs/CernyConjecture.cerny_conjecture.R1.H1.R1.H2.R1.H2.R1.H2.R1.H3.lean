import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A letter of rank at most eleven from 74 states

An expensive ten-set forces short returns to respect the colliding
pair. Count states in the reachable sets on both sides, or price a
collision on the remaining nine labels. The short-return estimate
extends along the tangent at 77. A single terminal-component argument
accounts for transient states.

Based on sections 51–57 of cerny-proof-notes by @wzcxykcywl233, including
the short-exit argument of @neiam00 and the odd-cycle bound of Beaudou,
Foucaud and Naserasr, Discrete Applied Mathematics 319 (2022), Corollary 5.
All graph lemmas used below are proved in this file.
-/
namespace LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem short_ball {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (S D : Finset Q) (hS : S.Nonempty) (hD : D ≠ Finset.univ) (k : ℕ)
    (inside : ∀ x ∈ S, ∀ w : List α, w.length ≤ k → M.evalFrom x w ∈ D) :
    S.card + k ≤ D.card := by
  classical
  let ball (j : ℕ) := Finset.univ.filter (fun y => ∃ x ∈ S, ∃ w : List α,
    w.length ≤ j ∧ M.evalFrom x w = y)
  have start (j : ℕ) : S ⊆ ball j := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, [], by simp, rfl⟩
  have mono (j : ℕ) : ball j ⊆ ball (j+1) := by
    intro y hy
    obtain ⟨x, hx, w, hw, he⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w, by omega, he⟩
  have next (j : ℕ) (hj : j < k) : (ball j).card < (ball (j+1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨mono j, ?_⟩
    intro eq
    have closed (y) (hy : y ∈ ball j) (a : α) : M.step y a ∈ ball j := by
      obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
      rw [eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, w ++ [a],
        by simp; omega, by simp [DFA.evalFrom_of_append, he]⟩
    have allwords (w : List α) (x) (hx : x ∈ ball j) : M.evalFrom x w ∈ ball j := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (closed _ hx a)
    apply hD
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := hS
    obtain ⟨w,he⟩ := reach x y
    have hy := allwords w x (start j hx)
    rw [he] at hy
    obtain ⟨b,hb,v,hv,ev⟩ := (Finset.mem_filter.mp hy).2
    exact ev ▸ inside b hb v (by omega)
  have grow (j : ℕ) (hj : j ≤ k) : S.card+j ≤ (ball j).card := by
    induction j with
    | zero => simpa using Finset.card_le_card (start 0)
    | succ j ih =>
      have h := ih (show j ≤ k by omega)
      have h' := next j (by omega)
      omega
  have sub : ball k ⊆ D := by
    intro y hy
    obtain ⟨x,hx,w,hw,he⟩ := (Finset.mem_filter.mp hy).2
    exact he ▸ inside x hx w hw
  exact (grow k le_rfl).trans (Finset.card_le_card sub)

theorem short_exit {α : Type*} {S : Type*} (A : DFA α S) (x : S) (D : Finset S)
    (hex : ∃ w : List α, A.evalFrom x w ∉ D) :
    ∃ w : List α, A.evalFrom x w ∉ D ∧ w.length ≤ D.card := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ A.evalFrom x w ∉ D
  have ex : ∃ k, P k := by
    obtain ⟨w, h⟩ := hex
    exact ⟨_, w, rfl, h⟩
  obtain ⟨w, hl, hout⟩ := Nat.find_spec ex
  have shortest (u : List α) (hu : A.evalFrom x u ∉ D) : w.length ≤ u.length :=
    hl ▸ Nat.find_min' ex ⟨u, rfl, hu⟩
  let s (i : ℕ) := A.evalFrom x (w.take i)
  have inside (i : ℕ) (hi : i < w.length) : s i ∈ D := by
    by_contra h
    have h' := shortest (w.take i) h
    simp [List.length_take, min_eq_left hi.le] at h'
    omega
  have different {i j : ℕ} (hij : i < j) (hj : j < w.length) : s i ≠ s j := by
    intro eq
    have hu : A.evalFrom x (w.take i ++ w.drop j) ∉ D := by
      rw [DFA.evalFrom_of_append, show A.evalFrom x (w.take i) = A.evalFrom x (w.take j) from eq,
        ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hout
    have h' := shortest _ hu
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at h'
    omega
  have inj : Set.InjOn s ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (different h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (different h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn s
    (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  exact ⟨w, hout, by simpa using count⟩

namespace WeightedBallGrowth
open Finset

def cost {γ : Type*} (p : γ → ℕ) (v : List γ) := (v.map p).sum
@[simp] theorem cost_nil {γ : Type*} (p : γ → ℕ) : cost p []=0 := rfl
@[simp] theorem cost_cons {γ : Type*} (p : γ → ℕ) (a : γ) (w : List γ) :
    cost p (a::w)=p a+cost p w := rfl
@[simp] theorem cost_append {γ : Type*} (p : γ → ℕ) (u v : List γ) :
    cost p (u++v)=cost p u+cost p v := by simp [cost]

def Stable {γ T : Type*} (D : DFA γ T) (cheap : γ → Prop) (X : Finset T) : Prop :=
  ∀ x∈X,∀ a,cheap a → D.step x a∈X

def Inside {γ T : Type*} (D : DFA γ T) (p : γ → ℕ) (b : ℕ) (X U : Finset T) : Prop :=
  ∀ x∈X,∀ w : List γ, cost p w≤b → D.evalFrom x w∈U

def Growth {γ T : Type*} [Fintype T] (D : DFA γ T) (p : γ → ℕ) (b j : ℕ) : Prop :=
  ∀ X U : Finset T,X.Nonempty → U≠univ → Inside D p b X U → X.card+j≤U.card

private theorem start_inside {γ T : Type*} {D : DFA γ T} {p : γ → ℕ} {b : ℕ} {X U : Finset T}
    (h : Inside D p b X U) : X⊆U := fun x hx => h x hx [] (by simp)

private theorem widen {γ T : Type*} [DecidableEq T] {D : DFA γ T} {p : γ → ℕ}
    {b now : ℕ} {X U : Finset T} (h : Inside D p b X U) (i : T) (hi : i∈X) (a : γ)
    (room : p a+now≤b) : Inside D p now (insert (D.step i a) X) U := by
  intro z hz w wl
  rcases mem_insert.mp hz with rfl|hx
  · exact h i hi (a::w) (by simp;omega)
  · exact h z hx w (by omega)

theorem full_can_leave {γ T : Type*} [Fintype T] (D : DFA γ T)
    (reach : ∀ i j, ∃ w : List γ,D.evalFrom i w=j) (X : Finset T)
    (ne : X.Nonempty) (proper : X≠univ) : ∃ x∈X,∃ a,D.step x a∉X := by
  classical
  by_contra! closed
  have stay (w : List γ) (x) (hx : x∈X) : D.evalFrom x w∈X := by
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih => exact ih _ (closed x hx a)
  obtain ⟨i,hi⟩ := ne
  apply proper;apply eq_univ_of_forall;intro j
  obtain ⟨w,hw⟩ := reach i j
  exact hw ▸ stay w i hi

theorem grow {γ T : Type*} [Fintype T] [DecidableEq T] (D : DFA γ T) (p : γ → ℕ)
    (cheap : γ → Prop) (C P : ℕ) (cl : C≤P)
    (localPrice : ∀ a,cheap a → p a≤C) (fullPrice : ∀ a,p a≤P)
    (reach : ∀ i j, ∃ w : List γ,D.evalFrom i w=j)
    (noChain : ∀ X Y : Finset T, X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (m : ℕ) : Growth D p (P+m*C) (m+1) := by
  classical
  have onlyCheap (m : ℕ) (Z X U : Finset T) (znon : Z.Nonempty) (zx : Z⊂X)
      (sz : Stable D cheap Z) (up : U≠univ) (ins : Inside D p (m*C) X U) :
      X.card+m≤U.card := by
    induction m generalizing X with
    | zero => simpa using card_le_card (start_inside ins)
    | succ m ih =>
      have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
      have notstable : ¬ Stable D cheap X := noChain Z X znon zx xp sz
      unfold Stable at notstable
      push Not at notstable
      obtain ⟨x,hx,a,cheapA,out⟩ := notstable
      have sub : X⊆insert (D.step x a) X := subset_insert _ _
      have ins' := widen ins x hx a (now:=m*C) (by have := localPrice a cheapA;rw [Nat.succ_mul];omega)
      have h := ih _ (lt_of_lt_of_le zx sub) ins'
      rw [card_insert_of_notMem out] at h
      omega
  induction m with
  | zero =>
    intro X U ne up ins
    have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
    obtain ⟨x,hx,a,out⟩ := full_can_leave D reach X ne xp
    have ins' := widen ins x hx a (now:=0) (by simpa using fullPrice a)
    have h := card_le_card (start_inside ins')
    rw [card_insert_of_notMem out] at h
    omega
  | succ m ih =>
    intro X U ne up ins
    have xp : X≠univ := fun eq => up (eq_univ_of_forall (fun i => start_inside ins (eq ▸ mem_univ i)))
    by_cases blocked : Stable D cheap X
    · obtain ⟨x,hx,a,out⟩ := full_can_leave D reach X ne xp
      have ins' := widen ins x hx a (now:=(m+1)*C) (by have := fullPrice a;omega)
      have sx : X⊂insert (D.step x a) X := ssubset_insert out
      have h := onlyCheap (m+1) X _ U ne sx blocked up ins'
      rw [card_insert_of_notMem out] at h
      omega
    · unfold Stable at blocked
      push Not at blocked
      obtain ⟨x,hx,a,cheapA,out⟩ := blocked
      have ins' := widen ins x hx a (now:=P+m*C) (by have := localPrice a cheapA;rw [Nat.succ_mul];omega)
      have h := ih _ _ (ne.mono (subset_insert _ _)) up ins'
      rw [card_insert_of_notMem out] at h
      omega

end WeightedBallGrowth

namespace DefectOneConnectivity
open Finset

def withGate {α J : Type*} (D : DFA α J) (s : J → J) : DFA (Option α) J where
  start := D.start
  step i z := match z with
    | none => s i
    | some a => D.step i a
  accept := D.accept
end DefectOneConnectivity

namespace SaturatedRows
open Finset Module
variable {I Q J α : Type*}
abbrev Row (Q : Type*) := Q →₀ ℚ
noncomputable abbrev push (f : Q → J) : Row Q →ₗ[ℚ] Row J := Finsupp.lmapDomain ℚ ℚ f
noncomputable def atom (x : Q) : Row Q := Finsupp.single x 1
noncomputable def tally [Fintype I] (f : I → Q) : Row Q := ∑ i,atom (f i)

theorem push_atom (f : Q → J) (x : Q) : push f (atom x)=atom (f x) := by simp [atom,push]
theorem push_tally [Fintype I] (f : Q → J) (g : I → Q) : push f (tally g)=tally (fun i => f (g i)) := by
  simp only [tally,map_sum,push_atom]
theorem bij [Fintype I] {f : I → I} (inj : Function.Injective f) : tally f=tally id := by
  let p:=Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  exact Equiv.sum_comp p atom

theorem read_one [Fintype I] (i : I) : tally (id : I → I) i=1 := by
  classical
  simp [tally,Finsupp.finsetSum_apply,atom,Finsupp.single_apply]
theorem read_empty [Fintype I] (f : I → Q) (q : Q) (miss : ∀ i,f i≠q) : tally f q=0 := by
  classical
  simp [tally,Finsupp.finsetSum_apply,atom,Finsupp.single_apply,miss]

theorem bij_iff [Fintype I] (f : I → I) : tally f=tally id ↔ Function.Injective f := by
  refine ⟨?_,bij⟩;intro same
  apply (Finite.injective_iff_surjective).mpr
  intro i;by_contra! absent
  have bad:=read_empty f i absent
  rw [same,read_one] at bad;norm_num at bad

def row (M : DFA α Q) (e : I → Q) (w : List α) (i : I) := M.evalFrom (e i) w
def ret (M : DFA α Q) (e : I → Q) (c : Q → J) (w : List α) (i : I) := c (row M e w i)
noncomputable def diff [Fintype I] (M : DFA α Q) (e : I → Q) (w : List α) :=
  tally (row M e w)-tally e

noncomputable def level [Fintype I] (M : DFA α Q) (e : I → Q) (d : ℕ) : Submodule ℚ (Row Q) :=
  Submodule.span ℚ {x | ∃ w : List α,w.length≤d ∧ x=diff M e w}

theorem gen [Fintype I] (M : DFA α Q) (e : I → Q) (w : List α) {d} (len : w.length≤d) :
    diff M e w∈level M e d := Submodule.subset_span ⟨w,len,rfl⟩

theorem mono [Fintype I] (M : DFA α Q) (e : I → Q) {i j : ℕ} (le : i≤j) : level M e i≤level M e j := by
  apply Submodule.span_mono;rintro _ ⟨w,wl,rfl⟩;exact ⟨w,wl.trans le,rfl⟩

theorem after [Fintype I] (M : DFA α Q) (e : I → Q) (u : List α) (a : α) :
    push (fun q => M.step q a) (diff M e u)=diff M e (u++[a])-diff M e [a] := by
  unfold diff;rw [map_sub,push_tally,push_tally]
  have append : row M e (u++[a])=fun i => M.step (row M e u i) a := by funext i;simp [row,DFA.evalFrom_of_append]
  have first : row M e [a]=fun i => M.step (e i) a := by funext i;rfl
  rw [append,first];abel

theorem projected [Fintype I] (M : DFA α Q) (e : I → Q) (c : Q → J) (u : List α) :
    push c (diff M e u)=tally (ret M e c u)-tally (c ∘ e) := by rw [diff,map_sub,push_tally,push_tally];rfl

theorem invisible [Fintype I] (M : DFA α Q) (e : I → Q) (c : Q → I) (u : List α)
    (zero : Function.Injective (c ∘ e)) :
    diff M e u∈(push c).ker ↔ Function.Injective (ret M e c u) := by
  rw [LinearMap.mem_ker,projected,bij zero,sub_eq_zero,bij_iff]

theorem ker_size [Fintype Q] [Fintype J] (c : Q → J) (surj : Function.Surjective c) :
    finrank ℚ (push c).ker=Fintype.card Q-Fintype.card J := by
  have onto : Function.Surjective (push c) := Finsupp.mapDomain_surjective surj
  have eq:=(push c).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_finsupp_self,Module.finrank_finsupp_self] at eq
  omega

end SaturatedRows

namespace SaturatedLayers
open Finset Module SaturatedRows
variable {I Q α : Type*} [Fintype I]

theorem plateau (M : DFA α Q) (e : I → Q) (i : ℕ) (eq : level M e i=level M e (i+1)) :
    ∀ w : List α,diff M e w∈level M e i := by
  let W:=level M e i
  have keep : level M e (i+1)≤W := eq.ge
  have first (a : α) : diff M e [a]∈W := keep (gen M e [a] (by simp))
  have stable (a : α) (x : Row Q) (hx : x∈W) : push (fun q => M.step q a) x∈W := by
    have inc : (level M e i).map (push (fun q => M.step q a))≤W := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨u,ul,rfl⟩
      change push (fun q => M.step q a) (diff M e u)∈W
      rw [after]
      exact W.sub_mem (keep (gen M e (u++[a]) (by simp;omega))) (first a)
    exact inc ⟨x,hx,rfl⟩
  intro w;induction w using List.reverseRecOn with
  | nil => exact gen M e [] (by simp)
  | append_singleton w a ih =>
    have new:=W.add_mem (stable a _ ih) (first a)
    simpa only [after,sub_add_cancel] using new

theorem strict (M : DFA α Q) (e : I → Q) (c : Q → I) (d : ℕ)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List α,¬Function.Injective (ret M e c w)) :
    (level M e d≤(push c).ker) ∧ ∀ i : ℕ,i<d → level M e i<level M e (i+1) := by
  have init : Function.Injective (c ∘ e) := short [] (by simp)
  have within : level M e d≤(push c).ker := by
    apply Submodule.span_le.mpr;rintro _ ⟨w,wl,rfl⟩
    exact (invisible M e c w init).mpr (short w wl)
  refine ⟨within,?_⟩
  intro i il;apply lt_of_le_of_ne (mono M e (Nat.le_succ i));intro eq
  obtain ⟨w,bad⟩:=late
  exact bad ((invisible M e c w init).mp (within (mono M e il.le (plateau M e i eq w))))
noncomputable def test (M : DFA α Q) (c : Q → I) (a : α) := push (fun q => c (M.step q a))
end SaturatedLayers

namespace LateWindow
open Finset Module SaturatedRows
variable {A Q I : Type*}
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (g : I → Fin 3)

noncomputable def scan (w : List A) :=
  push (fun q => g (c (M.evalFrom q w)))

noncomputable def blind (k : ℕ) : Submodule ℚ (Row Q) where
  carrier := {z | push c z=0 ∧ ∀w : List A,w.length≤k → scan M c g w z=0}
  add_mem' := by
    rintro x y ⟨xc,xg⟩ ⟨yc,yg⟩
    exact ⟨by rw [map_add,xc,yc,zero_add], fun w wl => by rw [map_add,xg w wl,yg w wl,zero_add]⟩
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  smul_mem' := by
    rintro t x ⟨xc,xg⟩
    exact ⟨by rw [map_smul,xc,smul_zero], fun w wl => by rw [map_smul,xg w wl,smul_zero]⟩

theorem move (q r : Q) (w : List A) :
    scan M c g w (atom q-atom r)=atom (g (c (M.evalFrom q w)))-atom (g (c (M.evalFrom r w))) := by
  simp only [scan,map_sub,push_atom]

theorem witness [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (base : Function.Injective (c ∘ e)) (onto : Function.Surjective g)
    (k : ℕ) (stable : ∀w : List A,w.length≤k+1 → ∀i,g (ret M e c w i)=g i)
    (a : Fin 3) :
    ∃ z∈blind M c g k, (∃ u : List A,u.length=k+1 ∧ scan M c g u z≠0) ∧
       ∀w : List A,w.length≤k+1 → ∃b : Fin 3,scan M c g w z=atom b-atom a := by
  classical
  obtain ⟨i,gi⟩:=onto a
  obtain ⟨b,ba⟩:=exists_ne a
  obtain ⟨j,gj⟩:=onto b
  have fixed (x : I) : g (c (e x))=g x:=stable [] (by simp) x
  have goal : ∃n : ℕ,∃w : List A,w.length=n ∧ g (c (M.evalFrom (e i) w))≠a := by
    obtain ⟨w,hw⟩:=reach (e i) (e j)
    exact ⟨w.length,w,rfl,by rw [hw,fixed,gj];exact ba⟩
  let n:=Nat.find goal
  obtain ⟨w,wl,out⟩:=Nat.find_spec goal
  have steady (s : List A) (sl : s.length<n) : g (c (M.evalFrom (e i) s))=a := by
    by_contra ne
    exact Nat.find_min goal sl ⟨s,rfl,ne⟩
  change w.length=n at wl
  have far : k+1<n := by
    by_contra! low
    exact out ((stable w (wl.le.trans low) i).trans gi)
  let t:=w.take (n-(k+1))
  let u:=w.drop (n-(k+1))
  have uw : t++u=w := List.take_append_drop _ _
  have ul : u.length=k+1:=by simp only [u,List.length_drop,wl];omega
  have tl : t.length=n-(k+1):=by simp only [t,List.length_take,wl];omega
  let q:=M.evalFrom (e i) t
  obtain ⟨z,hz⟩:=(Finite.injective_iff_bijective.mp base).2 (c q)
  change c (e z)=c q at hz
  have gz : g z=a:=by rw [←fixed z,hz];exact steady t (by omega)
  let v:=atom q-atom (e z)
  have act (s : List A) (sl : s.length≤k+1) :
      scan M c g s v=atom (g (c (M.evalFrom (e i) (t++s))))-atom a := by
    have right : g (c (M.evalFrom (e z) s))=a:=(stable s sl z).trans gz
    rw [show v=atom q-atom (e z) from rfl,move,right,DFA.evalFrom_of_append]
  refine ⟨v,⟨?_,?_⟩,⟨u,ul,?_⟩,fun s sl => ⟨_,act s sl⟩⟩
  · simp only [v,map_sub,push_atom,hz,sub_self]
  · intro s sl
    rw [act s (by omega),steady _ (by simp;omega),sub_self]
  · rw [act u ul.le,uw]
    intro zero
    have val:=congrArg (fun z : Row (Fin 3) => z a) zero
    simp [atom,Ne.symm out] at val

theorem two [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (base : Function.Injective (c ∘ e)) (onto : Function.Surjective g)
    (k : ℕ) (stable : ∀w : List A,w.length≤k+1 → ∀i,g (ret M e c w i)=g i) :
    finrank ℚ (blind M c g (k+1))+2 ≤ finrank ℚ (blind M c g k) := by
  classical
  obtain ⟨x,hx,⟨u,ul,xu⟩,ax⟩:=witness M e c g reach base onto k stable 0
  obtain ⟨b,bx⟩:=ax u ul.le
  have b0 : b≠0:=by intro eq;rw [bx,eq,sub_self] at xu;contradiction
  obtain ⟨d,d0,db⟩ : ∃d : Fin 3,d≠0 ∧ d≠b := by
    exact (show ∀ b : Fin 3,∃d : Fin 3,d≠0 ∧ d≠b by decide) b
  obtain ⟨y,hy,⟨v,vl,yv⟩,ay⟩:=witness M e c g reach base onto k stable d
  obtain ⟨f,fy⟩:=ay u ul.le
  have obs : ∃ i : Fin 3,scan M c g u x i≠0 ∧ scan M c g u y i=0 := by
    by_cases z : f=0
    · exact ⟨b,by simp [bx,atom,b0],
        by simp [fy,atom,z,b0,db.symm]⟩
    · exact ⟨0,by simp [bx,atom,b0.symm],
        by simp [fy,atom,Ne.symm z,d0.symm]⟩
  obtain ⟨i,xn,yn⟩:=obs
  let read : Row Q →ₗ[ℚ] ℚ := (Finsupp.lapply i).comp (scan M c g u)
  let L:=blind M c g k ⊓ read.ker
  have below : blind M c g (k+1) < L := by
    apply lt_of_le_not_ge
    · intro z hz
      refine ⟨⟨hz.1,fun w wl => hz.2 w (by omega)⟩,?_⟩
      change scan M c g u z i = 0
      rw [hz.2 u ul.le];rfl
    · intro ne
      have inside : y∈L:=⟨hy,yn⟩
      exact yv ((ne inside).2 v vl.le)
  have above : L < blind M c g k := lt_of_le_not_ge inf_le_left (fun ne => xn (ne hx).2)
  have a1:=Submodule.finrank_lt_finrank_of_lt below
  have a2:=Submodule.finrank_lt_finrank_of_lt above
  omega
end LateWindow

end LongReturns

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open LongReturns

namespace CernyTerminalSplice

open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem stays_inside {α Q : Type*} (M : DFA α Q) (D : Finset Q)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) (w : List α) :
    ∀ x ∈ D, M.evalFrom x w ∈ D := by
  induction w with
  | nil => simp
  | cons a w ih =>
    intro x hx
    exact ih (M.step x a) (closed x hx a)

theorem short_entry {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (D : Finset Q) (ne : D.Nonempty) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (x : Q) :
    ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ Fintype.card Q - D.card := by
  classical
  obtain ⟨v,y,hv⟩ := sync
  obtain ⟨b,hb⟩ := ne
  have hy : y ∈ D := hv b ▸ stays_inside M D closed v b hb
  have exitD : ∃ t : List α, M.evalFrom x t ∉ Dᶜ := by
    exact ⟨v, by simpa [hv x] using hy⟩
  obtain ⟨t,ht,hlen⟩ := short_exit M x Dᶜ exitD
  exact ⟨t, by simpa using ht, by simpa [Finset.card_compl] using hlen⟩

private theorem capture_list {α Q : Type*} (M : DFA α Q) (D : Finset Q) (L : ℕ)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (reach : ∀ x, ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ L)
    (xs : List Q) : ∀ u : List α, ∃ v : List α,
      v.length ≤ xs.length * L ∧ ∀ x ∈ xs, M.evalFrom x (u ++ v) ∈ D := by
  induction xs with
  | nil => intro u; exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    intro u
    obtain ⟨t,ht,hcost⟩ := reach (M.evalFrom x u)
    obtain ⟨v,hv,hh⟩ := ih (u ++ t)
    refine ⟨t ++ v, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [DFA.evalFrom_of_append] using
          stays_inside M D closed v (M.evalFrom (M.evalFrom q u) t) ht
      · simpa [List.append_assoc] using hh q hq

theorem capture_survivors {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (L : ℕ) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (reach : ∀ x, ∃ t : List α, M.evalFrom x t ∈ D ∧ t.length ≤ L)
    (p : List α) :
    ∃ v : List α, v.length ≤ ((univ.image (fun x => M.evalFrom x p)) \ D).card * L ∧
      ∀ x, M.evalFrom x (p ++ v) ∈ D := by
  classical
  let T := univ.image (fun x => M.evalFrom x p)
  obtain ⟨v,hv,hcap⟩ := capture_list M D L closed reach (T \ D).toList []
  refine ⟨v, by simpa [T] using hv, ?_⟩
  intro x
  rw [DFA.evalFrom_of_append]
  by_cases hx : M.evalFrom x p ∈ D
  · exact stays_inside M D closed v _ hx
  · have hm : M.evalFrom x p ∈ T := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    simpa using hcap _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hm,hx⟩))

theorem terminal_splice {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (ne : D.Nonempty) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (p : List α) (k : ℕ)
    (rank : (univ.image (fun x => M.evalFrom x p)).card ≤ k)
    (s : List α) (y : Q) (suffix : ∀ b ∈ D, M.evalFrom b s = y) :
    ∃ v : List α, v.length ≤ k * (Fintype.card Q - D.card) ∧
      (∀ x, M.evalFrom x (p ++ v) ∈ D) ∧ M.IsSynchronizingWord (p ++ v ++ s) ∧
      (p ++ v ++ s).length ≤ p.length + k * (Fintype.card Q - D.card) + s.length := by
  classical
  obtain ⟨v,hv,hcap⟩ := capture_survivors M D _ closed (short_entry M D ne closed sync) p
  have cost := hv.trans (Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans rank))
  refine ⟨v,cost,hcap,⟨y,fun x => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append]
    exact suffix _ (hcap x)
  · simp only [List.length_append]
    omega

def restricted {α Q : Type*} (M : DFA α Q) (D : Finset Q) (d : D)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) : DFA α D where
  start := d
  step x a := ⟨M.step x.val a, closed _ x.property a⟩
  accept := {x | x.val ∈ M.accept}

theorem restricted_eval {α Q : Type*} (M : DFA α Q) (D : Finset Q) (d : D)
    (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D) (s : List α) (b : D) :
    ((restricted M D d closed).evalFrom b s).val = M.evalFrom b.val s := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => exact ih _

theorem splice_restricted {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D)
    (sync : M.IsSynchronizing) (p : List α) (k : ℕ)
    (rank : (univ.image (fun x => M.evalFrom x p)).card ≤ k)
    (s : List α) (suffix : (restricted M D d closed).IsSynchronizingWord s) :
    ∃ v : List α, v.length ≤ k * (Fintype.card Q - D.card) ∧
      (∀ x, M.evalFrom x (p ++ v) ∈ D) ∧ M.IsSynchronizingWord (p ++ v ++ s) ∧
      (p ++ v ++ s).length ≤ p.length + k * (Fintype.card Q - D.card) + s.length := by
  obtain ⟨y,hy⟩ := suffix
  apply terminal_splice M D ⟨d.val,d.property⟩ closed sync p k rank s y.val
  intro b hb
  simpa [restricted_eval] using congrArg Subtype.val (hy ⟨b,hb⟩)

theorem exists_terminal {α Q : Type*} [Fintype Q] (M : DFA α Q) (sync : M.IsSynchronizing) :
    ∃ (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ a, M.step x a ∈ D),
      (restricted M D d closed).IsSynchronizing ∧
      ∀ x y : D, ∃ w : List α, (restricted M D d closed).evalFrom x w = y := by
  classical
  obtain ⟨t,b,ht⟩ := sync
  let D := univ.filter (fun q => ∃ w : List α, M.evalFrom b w = q)
  have memD (q : Q) : q ∈ D ↔ ∃ w : List α, M.evalFrom b w=q := by simp [D]
  have hb : b ∈ D := (memD b).mpr ⟨[], rfl⟩
  have hc : ∀ x ∈ D, ∀ a, M.step x a ∈ D := by
    intro x hx a
    obtain ⟨w,hw⟩ := (memD x).mp hx
    exact (memD _).mpr ⟨w ++ [a], by simp [DFA.evalFrom_of_append,hw]⟩
  refine ⟨D,⟨b,hb⟩,hc,⟨t,⟨b,hb⟩,fun x => ?_⟩,?_⟩
  · apply Subtype.ext
    rw [restricted_eval,ht]
  · intro x y
    obtain ⟨v,hv⟩ := (memD _).mp y.property
    refine ⟨t ++ v,Subtype.ext ?_⟩
    rw [restricted_eval,DFA.evalFrom_of_append,ht,hv]

end CernyTerminalSplice

namespace CernyTerminalBudgets
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem small_power {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (sync : M.IsSynchronizing) : ∃ s, M.IsSynchronizingWord s ∧ s.length ≤ 2^Fintype.card Q := by
  classical
  let A : DFA α (Finset Q) := ⟨fun X a => X.image (fun q => M.step q a), univ, ∅⟩
  have replay (w : List α) (X : Finset Q) : A.evalFrom X w = X.image (fun q => M.evalFrom q w) := by
    induction w generalizing X with
    | nil => simp
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      change (X.image (fun q => M.step q a)).image _ = _
      simp [Finset.image_image, DFA.evalFrom_cons, Function.comp_def]
  let bad := univ.filter (fun X : Finset Q => 1 < X.card)
  have mem_bad (X : Finset Q) : X ∉ bad ↔ X.card ≤ 1 := by simp [bad]
  obtain ⟨v,q,hv⟩ := sync
  have hsmall : (A.evalFrom univ v).card ≤ 1 := by
    rw [replay]
    exact Finset.card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      rw [hv,hv])
  obtain ⟨t,ht,hle⟩ := short_exit A univ bad ⟨v,(mem_bad _).mpr hsmall⟩
  have h := (mem_bad _).mp ht
  rw [replay] at h
  refine ⟨t,sync_of_one M h,hle.trans ?_⟩
  simpa using Finset.card_le_univ bad

end CernyTerminalBudgets

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace LongReturns

namespace LateFrontier
open Finset Module SaturatedRows LateWindow
variable {A Q I : Type*}
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (g : I → Fin 3)

def Hit (w : List A) (q : Q) := ∃ i : I,row M e w i=q
def Fresh (j : ℕ) (q : Q) :=
  (∃ w : List A,w.length≤j+1 ∧ Hit M e w q) ∧
  ∀ w : List A,w.length≤j → ¬ Hit M e w q
def Uniform (j : ℕ) : Prop :=
  ∀ x y : Q,Fresh M e j x → Fresh M e j y →
    ∀ w : List A,w.length≤j+1 → Hit M e w x → Hit M e w y
noncomputable def losses (m : ℕ) : ℕ := by
  classical
  exact ((range m).filter (fun j => ¬ Uniform M e j)).card

theorem read [Fintype I] (w : List A) (q : Q) (inj : Function.Injective (row M e w))
    (hit : Hit M e w q) : tally (row M e w) q=1 := by
  classical
  obtain ⟨i,rfl⟩:=hit
  unfold tally
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · simp [atom]
  · intro j _ ji
    have ne : row M e w i≠row M e w j:=fun eq => ji (inj eq.symm)
    simp [atom,ne]
  · simp

theorem splitCost [Fintype Q] [Fintype I] (j : ℕ)
    (perms : ∀ w : List A,w.length≤j+1 → Function.Injective (ret M e c w))
    (bad : ¬ Uniform M e j) :
    finrank ℚ (level M e j)+2 ≤ finrank ℚ (level M e (j+1)) := by
  classical
  unfold Uniform at bad
  push Not at bad
  obtain ⟨x,y,fx,fy,w,wl,xw,yw⟩:=bad
  obtain ⟨u,ul,yu⟩:=fy.1
  have none (v : List A) (q : Q) (miss : ¬ Hit M e v q) : tally (row M e v) q=0:=
    read_empty _ _ (fun i eq => miss ⟨i,eq⟩)
  have initial (q : Q) (fq : Fresh M e j q) : tally e q=0:=none [] q (fq.2 _ (by simp))
  have before (q : Q) (fq : Fresh M e j q) : level M e j≤(Finsupp.lapply (R:=ℚ) (M:=ℚ) q).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,vl,rfl⟩
    change diff M e v q=0
    rw [diff,Finsupp.sub_apply,initial q fq,none v q (fq.2 v vl),sub_self]
  have after (v : List A) (vl : v.length≤j+1) (q : Q) (fq : Fresh M e j q) (vq : Hit M e v q) :
      diff M e v q=1:=by
    have inj : Function.Injective (row M e v):=fun _ _ eq => perms v vl (congrArg c eq)
    rw [diff,Finsupp.sub_apply,initial q fq,read M e v q inj vq,sub_zero]
  let K:=level M e (j+1) ⊓ (Finsupp.lapply (R:=ℚ) (M:=ℚ) y).ker
  have below : level M e j < K:=by
    apply lt_of_le_not_ge (le_inf (SaturatedRows.mono M e (Nat.le_succ _)) (before y fy))
    intro incl
    have hw : diff M e w∈K:=by
      refine ⟨gen M e w wl,?_⟩
      change diff M e w y=0
      rw [diff,Finsupp.sub_apply,initial y fy,none w y yw,sub_self]
    have zero : diff M e w x=0:=before x fx (incl hw)
    exact one_ne_zero ((after w wl x fx xw).symm.trans zero)
  have above : K < level M e (j+1):=by
    apply lt_of_le_not_ge inf_le_left
    intro incl
    have zero : diff M e u y=0:=(incl (gen M e u ul)).2
    exact one_ne_zero ((after u ul y fy yu).symm.trans zero)
  have b:=Submodule.finrank_lt_finrank_of_lt below
  have a:=Submodule.finrank_lt_finrank_of_lt above
  omega

theorem growth [Fintype Q] [Fintype I] (D : ℕ)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w)) :
    level M e D≤(push c).ker ∧ ∀ i : ℕ,i≤D → i+losses M e i≤finrank ℚ (level M e i) := by
  classical
  obtain ⟨top,inc⟩:=SaturatedLayers.strict M e c D perms late
  have dims (i : ℕ) (id : i≤D) : i+losses M e i≤finrank ℚ (level M e i) := by
    induction i with
    | zero => simp [losses]
    | succ i ih =>
      have prior:=ih (by omega)
      by_cases good : Uniform M e i
      · have advance:=Submodule.finrank_lt_finrank_of_lt (inc i (by omega))
        have eq : losses M e (i+1)=losses M e i:=by simp [losses,range_add_one,filter_insert,good]
        omega
      · have advance:=splitCost M e c i (fun w wl => perms w (wl.trans id)) good
        have eq : losses M e (i+1)=losses M e i+1:=by simp [losses,range_add_one,filter_insert,good]
        omega
  exact ⟨top,dims⟩
theorem bound [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (ontoC : Function.Surjective c) (onto : Function.Surjective g)
    (l D : ℕ) (ld : l≤D)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w))
    (stable : ∀w : List A,w.length≤l → ∀i,g (ret M e c w i)=g i) :
    D+l+losses M e (D-l)≤Fintype.card Q-Fintype.card I := by
  classical
  have base : Function.Injective (c ∘ e):=perms [] (by simp)
  have drop (k : ℕ) (kl : k≤l) : finrank ℚ (blind M c g k)+2*k ≤ Fintype.card Q-Fintype.card I := by
    induction k with
    | zero =>
      have sub : blind M c g 0 ≤ (push c).ker := fun _ h => h.1
      simpa [ker_size c ontoC] using Submodule.finrank_mono sub
    | succ k ih =>
      have step:=two M e c g reach base onto k (fun w wl => stable w (by omega))
      have old:=ih (by omega)
      omega
  have top:=drop l le_rfl
  obtain ⟨_,dims⟩:=growth M e c D perms late
  have lower : level M e (D-l) ≤ blind M c g l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    refine ⟨(invisible M e c w base).mpr (perms w (by omega)),?_⟩
    intro u ul
    have proj : scan M c g u (diff M e w)=
        push g (tally (ret M e c (w++u))-tally (ret M e c u)) := by
      unfold scan
      rw [projected,map_sub,push_tally,push_tally]
      simp [ret,row,Function.comp_def,DFA.evalFrom_of_append]
      rfl
    rw [proj,bij (perms _ (by simp;omega)),bij (perms _ (by omega)),sub_self,map_zero]
  have a1:=Submodule.finrank_mono lower
  have a2:=dims (D-l) (by omega)
  omega
end LateFrontier

end LongReturns

namespace LongReturns
namespace ChromaticFive
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*}

def Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
  ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

def PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
  ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

theorem Cheap.refl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

theorem Cheap.symm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
  obtain ⟨u,ul,eq⟩ := h
  exact ⟨u,ul,eq.symm⟩

theorem drop [DecidableEq Q] (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
    (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
      (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
  classical
  by_cases small : T.card<k
  · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
  have sz : T.card=k := by omega
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
    (fun _ _ h => ix.symm.injective (Subtype.ext h))
  refine ⟨u,ul,?_⟩
  let a (x : Q) := M.evalFrom x u
  have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
    diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
  change (T.image a).card ≤ k-1
  omega

end ChromaticFive

namespace FourPalette
def edge (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i=j then true else
  let lo := min i.val j.val
  let hi := max i.val j.val
  b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
     else if lo=1 then (if hi=2 then 3 else 4) else 5)
def noTri (b : Fin 6 → Bool) : Prop :=
  ∀ i j k : Fin 4,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true
def covers (b : Fin 6 → Bool) (p : Fin 4 → Fin 2) : Prop :=
  ∀ i j,p i=p j → edge b i j=true
end FourPalette

namespace ChromaticFourTail
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
theorem step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
    (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
    (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  classical
  intro s _
  have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
      ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
    by_cases full : Function.Surjective (p ∘ c)
    · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
    · refine ⟨[],by simp,?_⟩
      intro inj
      apply full
      intro y
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
      exact ⟨s x,by simpa using hx⟩
  obtain ⟨u,ul,bad⟩ := collision
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := easy _ _ eq
  exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
    by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

end ChromaticFourTail

namespace LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩

end LowWord
end LongReturns

namespace LongReturns.CommonCore
open Finset ChromaticFive

section
variable {I : Type*} [DecidableEq I]

def Independent (R : I → I → Prop) (X : Finset I) : Prop :=
  ∀ x∈X,∀ y∈X,x≠y → ¬R x y

end
end LongReturns.CommonCore

namespace LongReturns.CommonCore
open Finset ChromaticFive
set_option maxHeartbeats 1200000 in
theorem breakFamily {α Q ι : Type*} [Fintype ι] [Nonempty ι] [Fintype Q] (m : ℕ) (hm : 0 < m) (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : ι → Q → ℚ) (e : Fin m → Q) (nz : ∀ x q,f x q≠0) (li : LinearIndependent ℚ f) :
    ∃ (v : List α) (a : ι),v.length ≤ Fintype.card Q-Fintype.card ι ∧ (∑ i,f a (M.evalFrom (e i) v))≠0 := by
  classical
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let Z : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin m, LinearMap.proj i
  have Z_apply (g : Fin m → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin m, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let orbit (v : List α) (a : ι) := fun q => f a (M.evalFrom q v)
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (a : ι), w.length ≤ k ∧ x = orbit w a}
  have gen (w : List α) (a : ι) {k} (hw : w.length ≤ k) : orbit w a ∈ V k :=
    Submodule.subset_span ⟨w, a, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, b, hl, rfl⟩
    exact ⟨w, b, hl.trans h, rfl⟩
  have dim0 : Fintype.card ι ≤ Module.finrank ℚ (V 0) := by
    have sub : Submodule.span ℚ (Set.range f) ≤ V 0 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact gen [] a le_rfl
    simpa only [finrank_span_eq_card li] using Submodule.finrank_mono sub
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [hm.ne'] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let x₀ := Classical.arbitrary ι
  have escape : orbit r x₀ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit,hz,hn,nz x₀ z] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r x₀ le_rfl))⟩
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
        rintro _ ⟨w, b, hl, rfl⟩
        exact gen (a :: w) b (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) : orbit w x₀ ∈ V j := by
      induction w with
      | nil => exact gen [] x₀ (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card ι + j ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q-Fintype.card ι := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (a : ι), w.length ≤ d ∧ orbit w a ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, b, hl, rfl⟩
    exact h w b hl
  obtain ⟨w, a, hw, hbad⟩ := witness
  exact ⟨w,a,hw.trans dlen,fun h => hbad ((memH _).mpr h)⟩

set_option maxHeartbeats 1200000 in
theorem stepMany {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hs : M.IsSynchronizing) (B k r : ℕ) (hk : 2≤k) (b : List α)
    (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.evalFrom q b=e (c q))
    (onto : Function.Surjective c) (S : Finset (Fin r)) (pos : S.Nonempty) (small : S.card<r)
    (shared : ∀ x∈S,∀ f : Fin k → Fin r, Function.Injective f →
      (∀ i j,i≠j → ¬Cheap M B (e (f i)) (e (f j))) → ∃ i,f i=x) :
    PairIn M k (B+b.length+(Fintype.card Q-S.card)) := by
  classical
  let _ : Nonempty S := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  let f (i : S) (q : Q) : ℚ := (if c q=i.val then (k:ℚ) else 0)-1
  have kp : (2:ℚ)≤k := by exact_mod_cast hk
  have nz (i : S) (q : Q) : f i q≠0 := by unfold f;split <;> linarith
  have li : LinearIndependent ℚ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a h i
    obtain ⟨u,out⟩ : ∃ u,u∉S := by
      by_contra! full
      have eq : S=univ := eq_univ_of_forall full
      simp [eq] at small
    obtain ⟨q,hq⟩ := onto u
    have miss (j : S) : u≠j.val := by intro eq;exact out (eq ▸ j.property)
    have total : (∑ j,a j)=0 := by
      have eval := congrFun h q
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hq,miss] using eval
    obtain ⟨z,hz⟩ := onto i.val
    have eval := congrFun h z
    have eq : a i * (k:ℚ)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hz,Subtype.val_inj,mul_sub,
        mul_ite,mul_zero,mul_one,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,total,sub_zero,Pi.zero_apply] using eval
    exact (mul_eq_zero.mp eq).resolve_right (by linarith)
  intro t _
  obtain ⟨w,x,wl,bad⟩ := breakFamily k (by omega) M hs f t nz li
  rw [Fintype.card_coe] at wl
  let g (i : Fin k) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin k) (ne : i≠j) : ¬Cheap M B (e (g i)) (e (g j)) := by
    rintro ⟨z,zl,eq⟩
    apply fail
    refine ⟨i,j,ne,w++b++z,by simp only [List.length_append];omega,?_⟩
    simp only [DFA.evalFrom_of_append,entry]
    exact eq
  have inj : Function.Injective g := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  obtain ⟨i,hi⟩ := shared x.val x.property g inj hard
  have form (j : Fin k) : f x (M.evalFrom (t j) w) = (if j=i then (k:ℚ) else 0)-1 := by
    change (if g j=x.val then (k:ℚ) else 0)-1=_
    simp only [←hi,inj.eq_iff]
  apply bad
  simp [form,Finset.sum_sub_distrib]

end LongReturns.CommonCore

namespace LongReturns.CommonCore
open Finset ChromaticFive
variable {I : Type} [Fintype I] [DecidableEq I]

theorem localMatch (R : I → I → Prop) (sym : ∀ i j,R i j → R j i) (k : ℕ)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    (D : Finset I) (ind : Independent R D)
    (avoid : ∀ i∈D,∃ X : Finset I,X.card=k ∧ Independent R X ∧ i∉X) :
    ∃ f : D → I,Function.Injective f ∧ ∀ x,x.val≠f x ∧ R x.val (f x) := by
  classical
  let N (A : Finset I) := univ.filter (fun j => ∃ i∈A,i≠j ∧ R i j)
  have edge (A : Finset I) (j : I) : j∈N A ↔ ∃ i∈A,i≠j ∧ R i j := by simp [N]
  have hall (A : Finset I) (sub : A⊆D) : A.card≤(N A).card := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases empty : A=∅
      · simp [empty]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨Y,yc,yi,out⟩ := avoid i (sub hi)
      have le : A∩Y⊂A := ssubset_of_subset_of_ne inter_subset_left (by
        intro eq; exact out (mem_inter.mp (show i∈A∩Y from by rw [eq];exact hi)).2)
      have old := ih _ le (le.le.trans sub)
      have mixed : Independent R (A∪(Y\N A)) := by
        intro x hx y hy ne
        rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
        · exact ind x (sub ax) y (sub ay) ne
        · exact fun xy => (mem_sdiff.mp by').2 ((edge _ _).mpr ⟨x,ax,ne,xy⟩)
        · exact fun xy => (mem_sdiff.mp bx).2 ((edge _ _).mpr ⟨y,ay,ne.symm,sym _ _ xy⟩)
        · exact yi x (mem_sdiff.mp bx).1 y (mem_sdiff.mp by').1 ne
      have room := cap _ mixed
      have inside : N (A∩Y)⊆N A\Y := by
        intro j hj
        obtain ⟨x,hx,ne,ed⟩ := (edge _ _).mp hj
        obtain ⟨ax,yx⟩ := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨(edge _ _).mpr ⟨x,ax,ne,ed⟩,fun h => yi _ yx _ h ne ed⟩
      have low := old.trans (card_le_card inside)
      have left := card_union_add_card_inter A (Y\N A)
      have right := card_le_card (show A∩(Y\N A) ⊆ A∩Y from
        fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
      have b1 := card_sdiff_add_card_inter Y (N A)
      have b2 := card_sdiff_add_card_inter (N A) Y
      rw [inter_comm Y] at b1
      omega
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun x : D => fun y : I => x.val≠y ∧ R x.val y)).mp
  intro A
  let X := A.image (fun x : D => x.val)
  have sub : X⊆D := by intro i hi;obtain ⟨j,_,rfl⟩ := mem_image.mp hi;exact j.property
  have eq : X.card=A.card := card_image_of_injective _ Subtype.val_injective
  rw [←eq]
  apply (hall X sub).trans
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,ne,ed⟩ := (edge _ _).mp hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,x,hx,ne,ed⟩
end LongReturns.CommonCore

namespace LongReturns.LowWord
open Finset ChromaticFive CommonCore
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem matched (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r : ℕ) (lo : 2≤k) (lt : k<r) (high : r≤2*k)
    (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-min (k-1) (2*k+1-r))) := by
  classical
  let S := univ.image (fun q => M.evalFrom q b)
  let ix : S ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : Fin r) : Q := (ix.symm i).val
  let c (q : Q) : Fin r := ix ⟨M.evalFrom q b,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q b=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  let R (i j : Fin r) := Cheap M B (e i) (e j)
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    let iy : Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,ne,ed⟩ := next (fun i => e (iy.symm i).val)
      (fun _ _ eq => iy.symm.injective (Subtype.ext (ei eq)))
    exact ind _ (sub (iy.symm i).property) _ (sub (iy.symm j).property)
      (fun h => ne (iy.symm.injective (Subtype.ext h))) ed
  let C := univ.filter (fun i : Fin r => ∀ X : Finset (Fin r),X.card=k → Independent R X → i∈X)
  by_cases wide : min (k-1) (2*k+1-r) ≤ C.card
  · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq wide
    rw [←sz]
    apply stepMany M hs B k r lo b e c entry onto T (card_pos.mp (by omega)) (by omega)
    intro x hx g gi hard
    have ind : Independent R (univ.image g) := by
      intro i hi j hj ne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact hard u v (fun eq => ne (congrArg g eq))
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp (sub hx)).2 _
      (by rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]) ind)
    exact ⟨i,hi⟩
  obtain ⟨u,hu⟩ : ∃ i,i∉C := by
    by_contra! full
    have eq : C=univ := eq_univ_of_forall full
    rw [eq,card_univ,Fintype.card_fin] at wide;omega
  have witness (i : Fin r) (hi : i∉C) : ∃ X : Finset (Fin r), X.card=k ∧ Independent R X ∧ i∉X := by
    by_contra! no
    exact hi (mem_filter.mpr ⟨mem_univ _,no⟩)
  obtain ⟨A,ac,ai,_⟩ := witness u hu
  let D := A\C
  have sub : C⊆A := fun i hi => (mem_filter.mp hi).2 _ ac ai
  have dc : D.card=k-C.card := by rw [show D=A\C from rfl,card_sdiff_of_subset sub,ac]
  have side : D⊆A := sdiff_subset
  obtain ⟨f,fi,hf⟩ := localMatch R (fun _ _ h => Cheap.symm h) k cap D
    (fun x hx y hy ne => ai x (side hx) y (side hy) ne)
    (fun x hx => witness x (mem_sdiff.mp hx).2)
  have dis : Disjoint A (univ.image f) := by
    apply disjoint_left.mpr
    intro j ja jf
    obtain ⟨x,_,rfl⟩ := mem_image.mp jf
    exact ai _ (side x.property) _ ja (hf x).1 (hf x).2
  have cover : A∪univ.image f=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_coe,ac,dc]
    omega
  have owner (i : Fin r) : ∃ x : A,i=x.val ∨ ∃ d : D,d.val=x.val ∧ f d=i := by
    rcases mem_union.mp (show i∈A∪univ.image f from cover ▸ mem_univ _) with h|h
    · exact ⟨⟨i,h⟩,.inl rfl⟩
    obtain ⟨d,_,eq⟩ := mem_image.mp h
    exact ⟨⟨d.val,side d.property⟩,.inr ⟨d,rfl,eq⟩⟩
  choose g own using owner
  let iy : A ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ac])
  have ok (i j : Fin r) (eq : iy (g i)=iy (g j)) : R i j := by
    have val := congrArg Subtype.val (iy.injective eq)
    rcases own i with h|⟨x,h,fx⟩ <;> rcases own j with t|⟨y,t,fy⟩
    · rw [show i=j from h.trans (val.trans t.symm)];exact Cheap.refl _ _ _
    · rw [show i=y.val from h.trans (val.trans t.symm),←fy];exact (hf y).2
    · rw [show j=x.val from t.trans (val.symm.trans h.symm),←fx];exact Cheap.symm (hf x).2
    · have same : x=y := Subtype.ext (h.trans (val.trans t.symm))
      rw [←fx,←fy,same];exact Cheap.refl _ _ _
  have hit := ChromaticFourTail.step M hs lo e b c entry (fun i => iy (g i)) B ok
  intro t ti
  obtain ⟨i,j,ne,w,wl,eff⟩ := hit t ti
  have size : r≤Fintype.card Q := by rw [←rank];exact card_le_univ _
  exact ⟨i,j,ne,w,by omega,eff⟩
end LongReturns.LowWord

namespace LongReturns.LowWord.Reuse
open Finset ChromaticFive

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
private theorem relax {M : DFA α Q} {k B C : ℕ} (p : PairIn M k B) (le : B ≤ C) :
    PairIn M k C := by
  intro e he
  obtain ⟨i, j, ne, w, wl, h⟩ := p e he
  exact ⟨i, j, ne, w, wl.trans le, h⟩

theorem start (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    PairIn M k (b.length + (Fintype.card Q - (k - 1))) := by
  obtain ⟨e, _, c, entry⟩ := label M b k hi rank
  have p := ChromaticFourTail.step M hs lo e b c entry id 0
    (fun i j h => by change i = j at h; subst j; exact Cheap.refl _ _ _)
  exact relax p (by omega)

theorem reuse (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r s : ℕ) (lo : 2 ≤ k) (size : k ≤ Fintype.card Q)
    (upper : r ≤ 2*k) (save₁ : s ≤ k-1) (save₂ : r+s ≤ 2*k+1)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ r)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B + b.length + (Fintype.card Q - s)) := by
  let m := (univ.image (fun q => M.evalFrom q b)).card
  change m ≤ r at rank
  by_cases small : m ≤ k
  · exact relax (start M hs b k lo size small) (by omega)
  have p := matched M hs b k m lo (by omega) (by omega) rfl B next
  exact relax p (by omega)

end LongReturns.LowWord.Reuse

namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q I : Type*}

abbrev Letter (α : Type*) (k : ℕ) := {u : List α // u.length ≤ k}

def action (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : DFA (Letter α k) I where
  start := c M.start
  step i u := c (M.evalFrom (e i) u.val)
  accept := Set.univ

theorem reflect (M : DFA α Q) (e : I → Q) (c : Q → I)
    (l k : ℕ) (lk : l≤k)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X : Finset I) (st : Stable (action M e c k) (fun u => u.val.length≤l) X)
    (u : List α) (ul : u.length≤l) (i : I) : ret M e c u i∈X ↔ i∈X := by
  classical
  have sub : X.image (ret M e c u) ⊆ X :=
    image_subset_iff.mpr (fun t h => st t h ⟨u,ul.trans lk⟩ ul)
  have eq : X.image (ret M e c u)=X :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (perm u ul)])
  constructor
  · intro h
    rw [←eq] at h
    obtain ⟨t,ht,hit⟩ := mem_image.mp h
    exact (perm u ul hit) ▸ ht
  · exact fun h => sub (mem_image_of_mem _ h)

variable [Fintype Q] [Fintype I]

theorem full (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (k : ℕ) (size : Fintype.card Q < Fintype.card I+2*k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u)) :
    ∀ i j : I, ∃ w : List (Letter α k), (action M e c k).evalFrom i w=j := by
  classical
  intro i j
  by_contra miss
  let D := action M e c k
  let X := univ.filter (fun t : I => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have xj : j∉X := fun h => miss (mem_filter.mp h).2
  have st : Stable D (fun u => u.val.length≤k) X := by
    intro x hx u _
    obtain ⟨w,rfl⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,w++[u],by rw [DFA.evalFrom_of_append];rfl⟩
  have keep := reflect M e c k k le_rfl perm X st
  have ei : Function.Injective e := fun _ _ h =>
    perm [] (by simp) (congrArg c h)
  let U := univ.filter (fun q => c q∈X)
  have mem (q : Q) : q∈U ↔ c q∈X := by simp [U]
  have pos : e i∈U := (mem _).mpr ((keep [] (by simp) i).mpr xi)
  have neg : e j∉U := fun h => xj ((keep [] (by simp) j).mp ((mem _).mp h))
  have left := short_ball M reach (X.image e) U ⟨e i,mem_image_of_mem _ xi⟩
    (fun eq => neg (eq ▸ mem_univ _)) k (by
      intro q hq u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      exact (mem _).mpr ((keep u hu t).mpr ht))
  have right := short_ball M reach (Xᶜ.image e) Uᶜ ⟨e j,mem_image_of_mem _ (mem_compl.mpr xj)⟩
    (fun eq => mem_compl.mp (show e i∈Uᶜ from eq ▸ mem_univ _) pos) k (by
      intro q hq u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      exact mem_compl.mpr (fun h => mem_compl.mp ht ((keep u hu t).mp ((mem _).mp h))))
  rw [card_image_of_injective _ ei] at left
  rw [card_image_of_injective _ ei,card_compl,card_compl] at right
  have := U.card_le_univ
  omega

theorem noChain (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (l k D : ℕ) (lk : l≤k) (kd : k≤D)
    (money : Fintype.card Q-Fintype.card I < D+l)
    (perm : ∀ u : List α,u.length≤D → Function.Injective (ret M e c u))
    (late : ∃ u : List α,¬ Function.Injective (ret M e c u)) :
    ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action M e c k) (fun u => u.val.length≤l) X →
      Stable (action M e c k) (fun u => u.val.length≤l) Y → False := by
  classical
  intro X Y xn xy yp sx sy
  have p (w : List α) (wl : w.length≤l) := perm w (wl.trans (lk.trans kd))
  have xu := reflect M e c l k lk p X sx
  have yu := reflect M e c l k lk p Y sy
  let g : I → Fin 3 := fun i => if i∈X then 0 else if i∈Y then 1 else 2
  have sur : Function.Surjective g := by
    obtain ⟨x,hx⟩ := xn
    obtain ⟨y,hyY,hyX⟩ := not_subset.mp xy.2
    obtain ⟨z,hz⟩ : ∃ z,z∉Y := by by_contra! nh; exact yp (eq_univ_of_forall nh)
    intro b
    fin_cases b
    · exact ⟨x,by simp [g,hx]⟩
    · exact ⟨y,by simp [g,hyX,hyY]⟩
    · have nz : z∉X := fun h => hz (xy.1 h)
      exact ⟨z,by simp [g,nz,hz]⟩
  have st (w : List α) (wl : w.length≤l) (i : I) : g (ret M e c w i)=g i := by
    simp [g,xu w wl i,yu w wl i]
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp)) i
    exact ⟨e j,hj⟩
  have b := LateFrontier.bound M e c g reach onto sur l D (lk.trans kd) perm late st
  omega
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q I : Type} [Fintype Q] [Fintype I]

def Trans (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ) :=
  ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j

def Two (M : DFA α Q) (e : I→Q) (c : Q→I) (l k : ℕ) :=
  ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
    Stable (action M e c k) (fun u => u.val.length≤l) X →
    Stable (action M e c k) (fun u => u.val.length≤l) Y → False

theorem thirds (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (l k : ℕ) (lk : l≤k)
    (size : Fintype.card Q < Fintype.card I+3*l)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u)) :
    Two M e c l k := by
  classical
  intro X Y xn xy yp sx sy
  have xu:=reflect M e c l k lk perm X sx
  have yu:=reflect M e c l k lk perm Y sy
  let g : I → Fin 3 := fun i => if i∈X then 0 else if i∈Y then 1 else 2
  have sur : Function.Surjective g := by
    obtain ⟨x,hx⟩ := xn
    obtain ⟨y,hyY,hyX⟩ := not_subset.mp xy.2
    obtain ⟨z,hz⟩ : ∃ z,z∉Y := by by_contra! nh; exact yp (eq_univ_of_forall nh)
    intro b
    fin_cases b
    · exact ⟨x,by simp [g,hx]⟩
    · exact ⟨y,by simp [g,hyX,hyY]⟩
    · have nz : z∉X := fun h => hz (xy.1 h)
      exact ⟨z,by simp [g,nz,hz]⟩
  have st (w : List α) (wl : w.length≤l) (i : I) : g (ret M e c w i)=g i := by
    simp [g,xu w wl i,yu w wl i]
  have ei : Function.Injective e := fun _ _ h => perm [] (by simp) (congrArg c h)
  have count (b : Fin 3) :
      (univ.filter (fun i => g i=b)).card+l ≤ (univ.filter (fun q => g (c q)=b)).card := by
    let V:=univ.filter (fun i => g i=b)
    let P:=univ.filter (fun q => g (c q)=b)
    obtain ⟨x,hx⟩:=sur b
    obtain ⟨a,ne⟩:=exists_ne b
    obtain ⟨y,hy⟩:=sur a
    have proper : P≠univ := by
      intro eq
      have good : e y∈P := eq ▸ mem_univ _
      exact ne (hy.symm.trans ((st [] (by simp) y).symm.trans (mem_filter.mp good).2))
    have hit : (V.image e).Nonempty := ⟨_,mem_image_of_mem e (mem_filter.mpr ⟨mem_univ x,hx⟩)⟩
    have h := short_ball M reach (V.image e) P hit proper l (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,(st w wl i).trans (mem_filter.mp hi).2⟩)
    rw [card_image_of_injective _ ei] at h
    exact h
  have sum := Finset.sum_le_sum (s:=univ) (fun b _ => count b)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have partition {J : Type} [Fintype J] (f : J→Fin 3) :
      ∑ b : Fin 3,(univ.filter (fun i => f i=b)).card = Fintype.card J := by
    simpa using (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  rw [partition g,partition (fun q => g (c q))] at sum
  omega

theorem partition [DecidableEq I] (M : DFA α Q) (e : I→Q) (c : Q→I) (l k : ℕ)
    (fail : ¬Trans M e c l) :
    ∃ U : Finset I,U.Nonempty ∧ Uᶜ.Nonempty ∧
      Stable (action M e c k) (fun u => u.val.length≤l) U := by
  classical
  unfold Trans at fail
  push Not at fail
  obtain ⟨i,j,no⟩:=fail
  let U := univ.filter (fun x => ∃ w : List (Letter α l),(action M e c l).evalFrom i w=x)
  refine ⟨U,⟨i,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩,⟨j,mem_compl.mpr ?_⟩,?_⟩
  · intro h
    obtain ⟨w,hw⟩:=(mem_filter.mp h).2
    exact no w hw
  intro x hx a ha
  obtain ⟨w,rfl⟩:=(mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,w++[⟨a.val,ha⟩],by rw [DFA.evalFrom_of_append];rfl⟩

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem first (M : DFA α Q) (hs : M.IsSynchronizing) (a : α) (r : ℕ)
    (ge : 2≤r) (rank : (univ.image (fun q => M.step q a)).card = r) :
    ∃ (e : Fin r → Q) (c : Q → Fin r), Function.Injective e ∧ Function.Surjective c ∧
      (∀ q, M.step q a = e (c q)) ∧
      ∃ v : List α,v.length≤Fintype.card Q-r+1 ∧ ¬Function.Injective (ret M e c v) ∧
      (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) ∧
      (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤r-1 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact rank)
  let e (i : Fin r) := (ix.symm i).val
  let c (q : Q) := ix ⟨M.step q a, mem_image.mpr ⟨q, mem_univ _, rfl⟩⟩
  have entry (q : Q) : M.step q a = e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun _ _ h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q, _, eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q, ei ((entry q).symm.trans eq)⟩
  obtain ⟨p,len,notp⟩ := short_fiber_collision M hs c onto e (by simp;omega)
  have small : p.length≤Fintype.card Q-r+1 := by simp at len;omega
  let loss (j : ℕ) := ∃ u : List α,u.length=j ∧ ¬Function.Injective (ret M e c u)
  have found : ∃ j,loss j := ⟨p.length,p,rfl,notp⟩
  obtain ⟨v,vl,bad⟩ := Nat.find_spec found
  have vd := vl.le.trans ((Nat.find_min' found (show loss p.length from ⟨p,rfl,notp⟩)).trans small)
  have earlier (u : List α) (ul : u.length<v.length) : Function.Injective (ret M e c u) := by
    by_contra ne
    exact Nat.find_min found (show u.length<Nat.find found by omega) ⟨u,rfl,ne⟩
  refine ⟨e,c,ei,onto,entry,v,vd,bad,earlier,?_⟩
  let s (i : Fin r) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤r-1 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset (Fin r)).card := by simp at ub ⊢;omega
    exact bad (show Function.Injective s from by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)

def radius (n r d : ℕ) := min ((n-r)/3+1) (n-r+2-d)
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth ChromaticFive
variable {α Q I γ : Type} [Fintype I] [DecidableEq I]

def fee {k : ℕ} (u : Letter α k) := u.val.length+1

omit [Fintype I] [DecidableEq I] in
theorem realize (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ) (w : List (Letter α k)) :
    ∃ z : List α,z.length≤cost fee w ∧ ∀ i,M.evalFrom (e i) z=e ((action M e c k).evalFrom i w) := by
  induction w with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨z,zl,hz⟩:=ih
    refine ⟨(b.val++[a])++z,by simp [fee] at zl ⊢;omega,?_⟩
    intro i
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.evalFrom (M.step (M.evalFrom (e i) b.val) a) z=_
    rw [entry,hz];rfl

def Turn (M : DFA α Q) (e : I→Q) (j B : ℕ) : Prop :=
  ∀ X : Finset I,X.card=j → ∃ (w : List α) (f : I→I),w.length≤B ∧
    (∀ i,M.evalFrom (e i) w=e (f i)) ∧ ∃ i∈X,∃ l∈X,i≠l ∧ f i=f l

theorem fromAvoid (M : DFA α Q) (e : I→Q) (D : DFA γ I)
    (p : γ→ℕ) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (raw : ∀ w : List γ,∃ z : List α,z.length≤cost p w ∧ ∀ i,M.evalFrom (e i) z=e (D.evalFrom i w))
    (h : List α) (s : I→I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y)
    (j B : ℕ) (avoid : ∀ H : Finset I,H.card=Fintype.card I-j →
      ∃ w : List γ,cost p w≤B ∧ Disjoint (H.image (fun i => D.evalFrom i w)) ({x,y}:Finset I)) :
    Turn M e j (B+h.length) := by
  classical
  intro X xc
  obtain ⟨w,wl,free⟩:=avoid Xᶜ (by rw [card_compl,xc])
  have inj : Function.Injective (fun i => D.evalFrom i w) := by
    clear wl free
    induction w with
    | nil => exact Function.injective_id
    | cons b w ih => exact ih.comp (perm b)
  have onto := Finite.surjective_of_injective inj
  obtain ⟨i,hi⟩:=onto x
  obtain ⟨l,hl⟩:=onto y
  change D.evalFrom i w=x at hi
  change D.evalFrom l w=y at hl
  have inside (i : I) (m : D.evalFrom i w∈({x,y}:Finset I)) : i∈X := by
    by_contra out
    exact disjoint_left.mp free (mem_image_of_mem _ (mem_compl.mpr out)) m
  obtain ⟨z,zl,hz⟩:=raw w
  refine ⟨z++h,fun i => s (D.evalFrom i w),by rw [List.length_append];omega,
    fun i => by rw [DFA.evalFrom_of_append,hz,gate],i,inside i (by simp [hi]),l,
    inside l (by simp [hl]),fun eq => xy (by rw [←hi,←hl,eq]),?_⟩
  simp only [hi,hl,hit]

omit [Fintype I] in
theorem continueAt (M : DFA α Q) (e : I→Q) (j B : ℕ) (pos : 0<j)
    (turn : Turn M e j B) (z : List α) (X : Finset I) (size : X.card≤j)
    (lands : ∀ q,∃ i∈X,M.evalFrom q z=e i) :
    ∃ w : List α,∃ Y : Finset I,w.length≤z.length+B ∧ Y.card≤j-1 ∧
      ∀ q,∃ i∈Y,M.evalFrom q w=e i := by
  classical
  by_cases eq : X.card=j
  swap
  · exact ⟨z,X,by omega,by omega,lands⟩
  obtain ⟨u,f,ul,act,i,hi,l,hl,ne,hit⟩:=turn X eq
  have red : (X.image f).card<X.card := by
    by_contra! bad
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le bad) hi hl hit)
  refine ⟨z++u,X.image f,by rw [List.length_append];omega,by omega,?_⟩
  intro q
  obtain ⟨p,hp,hq⟩:=lands q
  exact ⟨_,mem_image_of_mem _ hp,by rw [DFA.evalFrom_of_append,hq,act]⟩

theorem prefixCost [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (nI : 3≤Fintype.card I)
    (h : List α) (s : I→I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) (B C : ℕ)
    (one : Turn M e (Fintype.card I-1) B) (two : Turn M e (Fintype.card I-2) C) :
    ∃ z : List α,z.length≤1+h.length+B+C ∧
      (univ.image (fun q => M.evalFrom q z)).card≤Fintype.card I-3 := by
  classical
  have low : (univ.image s).card≤Fintype.card I-1 := by
    have up:=(univ.image s).card_le_univ
    by_contra! fail
    have eq : (univ.image s).card=(univ : Finset I).card := by rw [card_univ];omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  obtain ⟨w,X,wl,xc,lands⟩:=continueAt M e _ _ (by omega) one (a::h) _ low
    (fun q => ⟨_,mem_image_of_mem s (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  obtain ⟨z,Y,zl,yc,done⟩:=continueAt M e _ _ (by omega) two w X (by omega) lands
  have sub : univ.image (fun q => M.evalFrom q z) ⊆ Y.image e := by
    intro q hq
    obtain ⟨r,_,rfl⟩:=mem_image.mp hq
    obtain ⟨i,hi,hit⟩:=done r
    exact mem_image.mpr ⟨i,hi,hit.symm⟩
  rw [List.length_cons] at wl
  exact ⟨z,by omega,(card_le_card sub).trans (card_image_le.trans (by omega))⟩

end LongReturns.OrbitWindow

namespace LongReturns.LowWord
open Finset ChromaticFive CommonCore
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem localPrice (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r : ℕ) (lo : 2≤k) (lt : k<r) (high : r≤2*k)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.evalFrom q b=e (c q))
    (onto : Function.Surjective c)
    (B : ℕ) (turn : OrbitWindow.Turn M e (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-min (k-1) (2*k+1-r))) := by
  classical
  let R (i j : Fin r) := Cheap M B (e i) (e j)
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,j,hj,ne,eq⟩:=turn Y sz
    exact ind _ (sub hi) _ (sub hj) ne ⟨w,wl,by rw [act,act,eq]⟩
  let C := univ.filter (fun i : Fin r => ∀ X : Finset (Fin r),X.card=k → Independent R X → i∈X)
  by_cases wide : min (k-1) (2*k+1-r) ≤ C.card
  · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq wide
    rw [←sz]
    apply stepMany M hs B k r lo b e c entry onto T (card_pos.mp (by omega)) (by omega)
    intro x hx g gi hard
    have ind : Independent R (univ.image g) := by
      intro i hi j hj ne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact hard u v (fun eq => ne (congrArg g eq))
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp (sub hx)).2 _
      (by rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]) ind)
    exact ⟨i,hi⟩
  obtain ⟨u,hu⟩ : ∃ i,i∉C := by
    by_contra! full
    have eq : C=univ := eq_univ_of_forall full
    rw [eq,card_univ,Fintype.card_fin] at wide;omega
  have witness (i : Fin r) (hi : i∉C) : ∃ X : Finset (Fin r), X.card=k ∧ Independent R X ∧ i∉X := by
    by_contra! no
    exact hi (mem_filter.mpr ⟨mem_univ _,no⟩)
  obtain ⟨A,ac,ai,_⟩ := witness u hu
  let D := A\C
  have sub : C⊆A := fun i hi => (mem_filter.mp hi).2 _ ac ai
  have dc : D.card=k-C.card := by rw [show D=A\C from rfl,card_sdiff_of_subset sub,ac]
  have side : D⊆A := sdiff_subset
  obtain ⟨f,fi,hf⟩ := localMatch R (fun _ _ h => Cheap.symm h) k cap D
    (fun x hx y hy ne => ai x (side hx) y (side hy) ne)
    (fun x hx => witness x (mem_sdiff.mp hx).2)
  have dis : Disjoint A (univ.image f) := by
    apply disjoint_left.mpr
    intro j ja jf
    obtain ⟨x,_,rfl⟩ := mem_image.mp jf
    exact ai _ (side x.property) _ ja (hf x).1 (hf x).2
  have cover : A∪univ.image f=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_coe,ac,dc]
    omega
  have owner (i : Fin r) : ∃ x : A,i=x.val ∨ ∃ d : D,d.val=x.val ∧ f d=i := by
    rcases mem_union.mp (show i∈A∪univ.image f from cover ▸ mem_univ _) with h|h
    · exact ⟨⟨i,h⟩,.inl rfl⟩
    obtain ⟨d,_,eq⟩ := mem_image.mp h
    exact ⟨⟨d.val,side d.property⟩,.inr ⟨d,rfl,eq⟩⟩
  choose g own using owner
  let iy : A ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ac])
  have ok (i j : Fin r) (eq : iy (g i)=iy (g j)) : R i j := by
    have val := congrArg Subtype.val (iy.injective eq)
    rcases own i with h|⟨x,h,fx⟩ <;> rcases own j with t|⟨y,t,fy⟩
    · rw [show i=j from h.trans (val.trans t.symm)];exact Cheap.refl _ _ _
    · rw [show i=y.val from h.trans (val.trans t.symm),←fy];exact (hf y).2
    · rw [show j=x.val from t.trans (val.symm.trans h.symm),←fx];exact Cheap.symm (hf x).2
    · have same : x=y := Subtype.ext (h.trans (val.trans t.symm))
      rw [←fx,←fy,same];exact Cheap.refl _ _ _
  have hit := ChromaticFourTail.step M hs lo e b c entry (fun i => iy (g i)) B ok
  intro t ti
  obtain ⟨i,j,ne,w,wl,eff⟩ := hit t ti
  have size : r≤Fintype.card Q := by simpa using Fintype.card_le_of_surjective c onto
  exact ⟨i,j,ne,w,by omega,eff⟩

end LongReturns.LowWord

namespace LongReturns.GenericHoles
open Finset WeightedBallGrowth
variable {γ I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem eval_perm (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (w : List γ) : ∃ f : Equiv.Perm I,∀ i,D.evalFrom i w=f i := by
  have inj : Function.Injective (fun i => D.evalFrom i w):=by
    induction w with
    | nil => exact Function.injective_id
    | cons b w ih => exact ih.comp (perm b)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

omit [Fintype I] in

theorem triangle (B : Finset (Finset I)) (existsEdge : B.Nonempty)
    (sizes : ∀ E∈B,E.card=2) (noCommon : ∀ i : I, ∃ E∈B,i∉E)
    (inter : ∀ E∈B,∀ F∈B, (E∩F).Nonempty) :
    ∃ C : Finset I, C.card≤3 ∧ ∀ E∈B,E⊆C := by
  obtain ⟨F,hF⟩ := existsEdge
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (sizes _ hF)
  obtain ⟨G,hG,na⟩ := noCommon a
  obtain ⟨v,hv⟩ := inter _ hF _ hG
  have vb : v=b := by
    have h := mem_inter.mp hv
    simp only [mem_insert,mem_singleton] at h
    rcases h.1 with rfl|ok
    · exact (na h.2).elim
    · exact ok
  have bg : b∈G := vb ▸ (mem_inter.mp hv).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<(G.erase b).card by rw [card_erase_of_mem bg,sizes _ hG];decide)
  have cb : c≠b := (mem_erase.mp hc).1
  have cg : c∈G := (mem_erase.mp hc).2
  have ca : c≠a := fun eq => na (eq ▸ cg)
  have bgc : G={b,c} := by
    symm
    apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    rw [sizes _ hG,card_pair cb.symm]
  obtain ⟨J,hJ,nb⟩ := noCommon b
  obtain ⟨w,hw⟩ := inter _ hF _ hJ
  have aj : a∈J := by
    have h := mem_inter.mp hw
    simp only [mem_insert,mem_singleton] at h
    rcases h.1 with rfl|rfl
    · exact h.2
    · exact (nb h.2).elim
  obtain ⟨w',hw'⟩ := inter _ hG _ hJ
  have cj : c∈J := by
    rw [bgc] at hw'
    have h := mem_inter.mp hw'
    simp only [mem_insert,mem_singleton] at h
    rcases h.1 with rfl|rfl
    · exact (nb h.2).elim
    · exact h.2
  have acj : J={a,c} := by
    symm
    apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    rw [sizes _ hJ,card_pair ca.symm]
  refine ⟨{a,b,c},?_,?_⟩
  · have := card_insert_le a ({b,c} : Finset I)
    rw [card_pair cb.symm] at this
    omega
  · intro E hE q hq
    obtain ⟨l,r,lr,rfl⟩ := card_eq_two.mp (sizes _ hE)
    obtain ⟨u,hu⟩ := inter _ hE _ hF
    obtain ⟨v,hv⟩ := inter _ hE _ hG
    obtain ⟨w,hw⟩ := inter _ hE _ hJ
    rw [bgc] at hv
    rw [acj] at hw
    simp only [mem_inter,mem_insert,mem_singleton] at hu hv hw hq ⊢
    grind

theorem moves (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (n : 5≤Fintype.card I) (p : γ → ℕ) (b t : ℕ)
    (two : Growth D p b 2) (three : Growth D p t 3)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List γ, cost p w≤t+b ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F := by
  classical
  let pre (v : List γ) := univ.filter (fun i => D.evalFrom i v ∈ F)
  let B := univ.filter (fun E : Finset I => ∃ v : List γ, cost p v≤b ∧ pre v=E)
  have pre_mem (v : List γ) (vl : cost p v≤b) : pre v∈B := mem_filter.mpr ⟨mem_univ _,v,vl,rfl⟩
  have pre_iff (v : List γ) (i : I) : i∈pre v ↔ D.evalFrom i v∈F := by simp [pre]
  have sizes (E) (hE : E∈B) : E.card=2 := by
    obtain ⟨v,_,rfl⟩ := (mem_filter.mp hE).2
    obtain ⟨p,hp⟩ := eval_perm D perm v
    have eq : pre v=F.image p.symm := by
      ext i
      rw [pre_iff,hp]
      exact ⟨fun h => mem_image.mpr ⟨p i,h,p.symm_apply_apply i⟩,fun h => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h;simpa using hj⟩
    rw [eq,card_image_of_injective _ p.symm.injective,forbid]
  have noCommon (i : I) : ∃ E∈B,i∉E := by
    by_contra! all
    have proper : F≠univ := by intro eq; rw [eq,card_univ] at forbid;omega
    have ball := two {i} F (by simp) proper (by
      intro x hx w wl; have hx' : x=i := by simpa using hx
      exact hx' ▸ (pre_iff w i).mp (all _ (pre_mem w wl)))
    rw [card_singleton,forbid] at ball
    omega
  have dis : ∃ E∈B,∃ G∈B,Disjoint E G := by
    by_contra! meet
    have inter (E) (hE : E∈B) (G) (hG : G∈B) : (E∩G).Nonempty := by
      exact not_disjoint_iff_nonempty_inter.mp (meet E hE G hG)
    obtain ⟨C,cardC,cover⟩ := triangle B ⟨_,pre_mem [] (by simp)⟩ sizes noCommon inter
    have cf : Fᶜ≠univ := by
      intro eq;have h := congrArg Finset.card eq
      rw [card_compl,forbid,card_univ] at h
      omega
    have cn : (Cᶜ).Nonempty := card_pos.mp (by rw [card_compl];omega)
    have ball := two Cᶜ Fᶜ cn cf (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (cover _ (pre_mem w wl) ((pre_iff w x).mpr h))))
    rw [card_compl,card_compl,forbid] at ball
    omega
  obtain ⟨E,hE,G,hG,dc⟩ := dis
  have upper : (E∪G).card≤4 := by rw [card_union_of_disjoint dc,sizes _ hE,sizes _ hG]
  have proper : E∪G≠univ := by intro eq;rw [eq,card_univ] at upper;omega
  obtain ⟨u,uL,escape⟩ : ∃ u : List γ, cost p u≤t ∧ ∃ i∈H, D.evalFrom i u∉E∪G := by
    by_contra! all
    have ball := three H (E∪G) (card_pos.mp (by omega)) proper (fun x hx w wl => all w wl x hx)
    omega
  obtain ⟨i,hi,out⟩ := escape
  have non : ¬((H.image (fun j => D.evalFrom j u)∩E).Nonempty ∧ (H.image (fun j => D.evalFrom j u)∩G).Nonempty) := by
    rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    let V := H.image (fun j => D.evalFrom j u)
    have outV : D.evalFrom i u∈V := mem_image_of_mem _ hi
    have vp := (mem_inter.mp hp).1
    have vq := (mem_inter.mp hq).1
    have pq : p≠q := fun eq => disjoint_left.mp dc (mem_inter.mp hp).2 (eq ▸ (mem_inter.mp hq).2)
    have eq : ({p,q}:Finset I)=V := by
      apply eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      rw [card_pair pq]
      exact card_image_le.trans holes.le
    rw [←eq] at outV
    rcases mem_insert.mp outV with h|h
    · exact out (mem_union_left _ (h ▸ (mem_inter.mp hp).2))
    · have h' := mem_singleton.mp h; exact out (mem_union_right _ (h' ▸ (mem_inter.mp hq).2))
  have chooseEdge : ∃ S∈B, Disjoint (H.image (fun j => D.evalFrom j u)) S := by
    by_cases d : Disjoint (H.image (fun j => D.evalFrom j u)) E
    · exact ⟨E,hE,d⟩
    · exact ⟨G,hG,by by_contra h;exact non ⟨not_disjoint_iff_nonempty_inter.mp d,not_disjoint_iff_nonempty_inter.mp h⟩⟩
  obtain ⟨S,hS,safe⟩ := chooseEdge
  obtain ⟨v,vL,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨u++v,by simp only [cost_append];omega,disjoint_left.mpr ?_⟩
  intro x hx xf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp safe (mem_image_of_mem _ hj) ((pre_iff v _).mpr (by simpa [DFA.evalFrom_of_append] using xf))

end LongReturns.GenericHoles

namespace LongReturns.GenericHoles
open Finset WeightedBallGrowth
variable {γ I : Type*} [Fintype I] [DecidableEq I]

section Edges
omit [Fintype I]
theorem cover {X U V : Finset I} (x : X.card=2) (uv : Disjoint U V)
    (xu : ¬Disjoint X U) (xv : ¬Disjoint X V) : X⊆U∪V := by
  obtain ⟨a,ax,au⟩:=not_disjoint_iff.mp xu
  obtain ⟨b,bx,bv⟩:=not_disjoint_iff.mp xv
  have ab : a≠b:=fun eq => disjoint_left.mp uv au (eq ▸ bv)
  have eq : ({a,b}:Finset I)=X:=eq_of_subset_of_card_le
    (by simp [insert_subset_iff,ax,bx]) (by rw [card_pair ab,x])
  rw [←eq]
  simp [insert_subset_iff,au,bv]

theorem inside {X U V : Finset I} (x : X.card=2) (u : U.card=2) (sub : X⊆U∪V)
    (ne : X≠U) : ¬Disjoint X V := by
  intro dis
  apply ne
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  exact (mem_union.mp (sub hi)).resolve_right (disjoint_left.mp dis hi)

theorem center {H F : Finset I → Prop}
    (hc : ∀ T,H T → T.card=2) (fc : ∀ T,F T → T.card=2)
    (hd : ∃ U V,H U ∧ H V ∧ Disjoint U V)
    (fd : ∃ P Q,F P ∧ F Q ∧ Disjoint P Q)
    (cross : ∀ U V,H U → F V → ¬Disjoint U V)
    {A B C D : Finset I} (ha : H A) (hb : H B) (ab : A≠B) (ab' : ¬Disjoint A B)
    (fc' : F C) (fd' : F D) (cd : C≠D) (cd' : ¬Disjoint C D) :
    ∃ T,(T=A ∨ T=B) ∧ (T=C ∨ T=D) ∧ ∀ Z,H Z → F Z → Z=T := by
  obtain ⟨U,V,hu,hv,uv⟩:=hd
  obtain ⟨P,Q,fp,fq,pq⟩:=fd
  have inH (X : Finset I) (h : H X) : X⊆P∪Q :=
    cover (hc X h) pq (cross X P h fp) (cross X Q h fq)
  have inF (X : Finset I) (h : F X) : X⊆U∪V :=
    cover (fc X h) uv (fun d => cross U X hu h d.symm) (fun d => cross V X hv h d.symm)
  have same (R S : Finset I) (rh : H R) (sf : F S) (ru : R≠U) (rv : R≠V) (sp : S≠P) (sq : S≠Q) : R=S:=by
    have subR : R⊆U∪V:=(inH R rh).trans (union_subset (inF P fp) (inF Q fq))
    have subS : S⊆P∪Q:=(inF S sf).trans (union_subset (inH U hu) (inH V hv))
    have ur:=inside (hc R rh) (hc V hv) (show R⊆V∪U by rw [union_comm];exact subR) rv
    have vr:=inside (hc R rh) (hc U hu) subR ru
    have ps:=inside (fc S sf) (fc Q fq) (show S⊆Q∪P by rw [union_comm];exact subS) sq
    have qs:=inside (fc S sf) (fc P fp) subS sp
    obtain ⟨i,ir,is'⟩:=not_disjoint_iff.mp (cross R S rh sf)
    obtain ⟨X,hx,ix,xr,ux⟩ : ∃ X,H X ∧ i∉X ∧ ¬Disjoint R X ∧ (X=U ∨ X=V):=by
      by_cases h : i∈U
      · exact ⟨V,hv,disjoint_left.mp uv h,vr,Or.inr rfl⟩
      · exact ⟨U,hu,h,ur,Or.inl rfl⟩
    obtain ⟨Y,hy,iy,ys⟩ : ∃ Y,F Y ∧ i∉Y ∧ ¬Disjoint S Y:=by
      by_cases h : i∈P
      · exact ⟨Q,fq,disjoint_left.mp pq h,qs⟩
      · exact ⟨P,fp,h,ps⟩
    have singleton (T : Finset I) (card : T.card=2) (it : i∈T)
        (tx : ¬Disjoint T X) (ty : ¬Disjoint T Y) : ∃ j,j∈X ∧ j∈Y ∧ T={i,j}:=by
      obtain ⟨j,jt,jx⟩:=not_disjoint_iff.mp tx
      have ij : i≠j:=fun h => ix (h ▸ jx)
      have eq : ({i,j}:Finset I)=T:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,it,jt]) (by rw [card_pair ij,card])
      obtain ⟨z,zt,zy⟩:=not_disjoint_iff.mp ty
      rw [←eq,mem_insert,mem_singleton] at zt
      exact ⟨j,jx,(zt.resolve_left (fun h => iy (h ▸ zy))) ▸ zy,eq.symm⟩
    obtain ⟨j,jx,jy,r⟩:=singleton R (hc R rh) ir xr (cross R Y rh hy)
    obtain ⟨k,kx,ky,s⟩:=singleton S (fc S sf) is' (fun d => cross X S hx sf d.symm) ys
    have jk : j=k:=by
      by_contra ne
      have xx : ({j,k}:Finset I)=X:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jx,kx]) (by rw [card_pair ne,hc X hx])
      have yy : ({j,k}:Finset I)=Y:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jy,ky]) (by rw [card_pair ne,fc Y hy])
      have exy := xx.symm.trans yy
      have fx : F X := exy.symm ▸ hy
      rcases ux with rfl|rfl
      · exact cross V _ hv fx uv.symm
      · exact cross U _ hu fx uv
    rw [r,s,jk]
  have other {M N X Y : Finset I} (mn : M≠N) (meet : ¬Disjoint M N) (d : Disjoint X Y) :
      ∃ T,(T=M ∨ T=N) ∧ T≠X ∧ T≠Y := by
    by_cases xm : M=X ∨ M=Y
    · by_cases xn : N=X ∨ N=Y
      · rcases xm with rfl|rfl <;> rcases xn with rfl|rfl <;> first | contradiction | exact (meet d.symm).elim
      · exact ⟨N,Or.inr rfl,fun h => xn (Or.inl h),fun h => xn (Or.inr h)⟩
    · exact ⟨M,Or.inl rfl,fun h => xm (Or.inl h),fun h => xm (Or.inr h)⟩
  obtain ⟨R,hr,ru,rv⟩:=other ab ab' uv
  obtain ⟨S,hs,sp,sq⟩:=other cd cd' pq
  have rh : H R:=by rcases hr with rfl|rfl <;> assumption
  have sf : F S:=by rcases hs with rfl|rfl <;> assumption
  have rs:=same R S rh sf ru rv sp sq
  refine ⟨R,hr,rs.symm ▸ hs,?_⟩
  intro Z hz fz
  have zu : Z≠U:=by rintro rfl; exact cross V _ hv fz uv.symm
  have zv : Z≠V:=by rintro rfl; exact cross U _ hu fz uv
  exact (same Z S hz sf zu zv sp sq).trans rs.symm

end Edges

theorem apart (H : Finset I → Prop) (size : ∀ E,H E → E.card=2) (start : ∃ E,H E)
    (none : ∀ i : I,∃ E,H E ∧ i∉E)
    (large : ∀ C : Finset I,C.card≤3 → (∀ E,H E → E⊆C) → False) :
    ∃ E G,H E ∧ H G ∧ Disjoint E G := by
  classical
  by_contra! meet
  let B:=univ.filter H
  have mem (E : Finset I) : E∈B ↔ H E:=by simp [B]
  obtain ⟨E,he⟩:=start
  obtain ⟨C,cc,cv⟩:=triangle B ⟨E,(mem E).mpr he⟩ (by simpa only [mem] using size)
    (by simpa only [mem] using none)
    (fun X hx Y hy => not_disjoint_iff_nonempty_inter.mp (meet X Y ((mem X).mp hx) ((mem Y).mp hy)))
  exact large C cc (fun U hu => cv U ((mem U).mpr hu))

def push (D : DFA γ I) (b : γ) (U : Finset I) := U.image (fun i => D.step i b)
def back (D : DFA γ I) (b : γ) (U : Finset I) := univ.filter (fun i => D.step i b∈U)
def pre (D : DFA γ I) (F : Finset I) (w : List γ) := univ.filter (fun i => D.evalFrom i w∈F)
theorem mem_pre (D : DFA γ I) (F : Finset I) (w : List γ) (i : I) :
    i∈pre D F w ↔ D.evalFrom i w∈F := by simp [pre]
@[simp] theorem pre_nil (D : DFA γ I) (F : Finset I) : pre D F []=F:=by ext i;exact mem_pre D F [] i
theorem pre_cons (D : DFA γ I) (F : Finset I) (b : γ) (w : List γ) :
    pre D F (b::w)=back D b (pre D F w):=by
  ext i
  rw [mem_pre,back,mem_filter,mem_pre,DFA.evalFrom_cons]
  simp
theorem pre_card (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (F : Finset I) (w : List γ) : (pre D F w).card=F.card:=by
  obtain ⟨q,hq⟩:=eval_perm D perm w
  have eq : pre D F w=F.image q.symm:=by
    ext i
    rw [mem_pre,hq]
    exact ⟨fun h => mem_image.mpr ⟨q i,h,q.symm_apply_apply i⟩,fun h => by
      obtain ⟨j,hj,rfl⟩:=mem_image.mp h;simpa using hj⟩
  rw [eq,card_image_of_injective _ q.symm.injective]
theorem back_inj (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a)) (b : γ) :
    Function.Injective (back D b):=by
  intro X Y eq
  ext i
  obtain ⟨j,rfl⟩:=Finite.surjective_of_injective (perm b) i
  simpa [back] using Finset.ext_iff.mp eq j
theorem back_push (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a)) (b : γ) (E : Finset I) :
    back D b (push D b E)=E:=by
  ext i
  simp [back,push,mem_image,(show ∀ x y,D.step x b=D.step y b ↔ x=y from fun _ _ => (perm b).eq_iff)]

theorem sameStable (D : DFA γ I) (nI : 5≤Fintype.card I) (cheap : γ→Prop)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (X Y : Finset I) (x : X.card=2) (y : Y.card=2) (inter : ¬Disjoint X Y)
    (sx : Stable D cheap X) (sy : Stable D cheap Y) : X=Y:=by
  by_contra neq
  have less : X∩Y⊂Y:=by
    refine ⟨inter_subset_right,?_⟩
    intro s
    exact neq (eq_of_subset_of_card_le (s.trans inter_subset_left) (by omega)).symm
  have proper : Y≠univ:=by intro t;rw [t,card_univ] at y;omega
  apply chain (X∩Y) Y (not_disjoint_iff_nonempty_inter.mp inter) less proper _ sy
  intro i hi b cb
  exact mem_inter.mpr ⟨sx i (mem_inter.mp hi).1 b cb,sy i (mem_inter.mp hi).2 b cb⟩

set_option maxHeartbeats 2200000 in
theorem forced (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (nI : 5≤Fintype.card I) (p : γ→ℕ) (cheap : γ→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List γ, D.evalFrom i w=j)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2)
    (W : ℕ) (room : 2*(K+L₀)≤W)
    (blocked : ∀ w : List γ,cost p w≤W → ¬Disjoint (H.image (fun i => D.evalFrom i w)) F) :
    W<3*K+L₀ ∧ H=F ∧ Stable D cheap F:=by
  classical
  have grows:=grow D p cheap L₀ K lk cp fp reach chain
  let L (w : List γ) := H.image (fun i => D.evalFrom i w)
  let R (w : List γ) := pre D F w
  let U (E : Finset I) := ∃ w : List γ,cost p w≤K+L₀ ∧ L w=E
  let V (E : Finset I) := ∃ w : List γ,cost p w≤K+L₀ ∧ R w=E
  have crossed (u v : List γ) (le : cost p u+cost p v≤W) : ¬Disjoint (L u) (R v):=by
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by simpa only [cost_append] using le))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have lc (w : List γ) : (L w).card=2:=by
    obtain ⟨p,hp⟩:=eval_perm D perm w
    simp only [L,hp,card_image_of_injective _ p.injective,holes]
  have rc (w : List γ) : (R w).card=2:=(pre_card D perm F w).trans forbid
  have uc (E : Finset I) (h : U E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc (E : Finset I) (h : V E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have lv (n : ℕ) (C : Finset I) (small : C.card≤4) (sub : ∀ w : List γ,cost p w≤K+n*L₀ → L w⊆C) :
      2+(n+1)≤C.card:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ] at small;omega
    have b:=grows n H C (card_pos.mp (by omega)) proper
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have rv (n : ℕ) (C : Finset I) (small : C.card≤4) (sub : ∀ w : List γ,cost p w≤K+n*L₀ → R w⊆C) :
      2+(n+1)≤C.card:=by
    have cf : Fᶜ≠univ:=by
      intro eq;have h:=congrArg Finset.card eq
      rw [card_compl,forbid,card_univ] at h
      omega
    have cn : (Cᶜ).Nonempty:=card_pos.mp (by rw [card_compl];omega)
    have b:=grows n Cᶜ Fᶜ cn cf (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (sub w wl ((mem_pre _ _ _ _).mpr h))))
    rw [card_compl,card_compl,forbid] at b
    omega
  have ud : ∃ E G,U E ∧ U G ∧ Disjoint E G:=by
    apply apart U uc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have nn : (Hᶜ).Nonempty:=card_pos.mp (by rw [card_compl,holes];omega)
      have proper : ({i} : Finset I)ᶜ≠univ:=by simp
      have b:=grows 1 Hᶜ ({i} : Finset I)ᶜ nn proper (by
        intro x hx w wl
        obtain ⟨y,hy,eq⟩:=mem_image.mp (all _ ⟨w,by simpa using wl,rfl⟩)
        obtain ⟨p,hp⟩:=eval_perm D perm w
        apply mem_compl.mpr
        intro h
        have e := (mem_singleton.mp h).trans eq.symm
        change D.evalFrom x w=D.evalFrom y w at e
        rw [hp,hp] at e
        exact (mem_compl.mp hx) ((p.injective e).symm ▸ hy))
      rw [card_compl,card_compl,holes] at b
      rw [card_singleton] at b;omega
    · intro C cc sub
      have b:=lv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  have vd : ∃ E G,V E ∧ V G ∧ Disjoint E G:=by
    apply apart V vc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have fp' : F≠univ:=by intro eq;rw [eq,card_univ] at forbid;omega
      have b:=grows 1 {i} F (by simp) fp' (by
        intro x hx w wl
        have ix : x=i:=by simpa using hx
        exact ix ▸ (mem_pre _ _ _ _).mp (all _ ⟨w,by simpa using wl,rfl⟩))
      rw [card_singleton,forbid] at b;omega
    · intro C cc sub
      have b:=rv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  obtain ⟨u,ul,ue⟩ : ∃ u : List γ,cost p u≤K ∧ L []≠L u:=by
    by_contra! eq
    have b:=lv 0 (L []) (by rw [lc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [lc] at b;omega
  obtain ⟨v,vl,ve⟩ : ∃ v : List γ,cost p v≤K ∧ R []≠R v:=by
    by_contra! eq
    have b:=rv 0 (R []) (by rw [rc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [rc] at b;omega
  have um (z : List γ) (zl : cost p z≤K) : ¬Disjoint (L []) (L z):=by
    intro d
    have le : (L []∪L z).card≤4:=by rw [card_union_of_disjoint d,lc,lc]
    have b:=rv 2 _ le (fun w wl => cover (rc _) d
      (fun h => crossed [] w (by simp;omega) h.symm) (fun h => crossed z w (by omega) h.symm))
    omega
  have vm (z : List γ) (zl : cost p z≤K) : ¬Disjoint (R []) (R z):=by
    intro d
    have le : (R []∪R z).card≤4:=by rw [card_union_of_disjoint d,rc,rc]
    have b:=lv 2 _ le (fun w wl => cover (lc _) d (crossed w [] (by simp;omega)) (crossed w z (by omega)))
    omega
  let U' (E : Finset I) := ∃ w : List γ,cost p w+(K+L₀)≤W ∧ L w=E
  let V' (E : Finset I) := ∃ w : List γ,cost p w+(K+L₀)≤W ∧ R w=E
  have extendU (E : Finset I) (h : U E) : U' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have extendV (E : Finset I) (h : V E) : V' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have uc' (E : Finset I) (h : U' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc' (E : Finset I) (h : V' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have ud' : ∃ E G,U' E ∧ U' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=ud;exact ⟨E,G,extendU _ e,extendU _ g,d⟩
  have vd' : ∃ E G,V' E ∧ V' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=vd;exact ⟨E,G,extendV _ e,extendV _ g,d⟩
  have crossL (E G : Finset I) (e : U' E) (g : V G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have crossR (E G : Finset I) (e : U E) (g : V' G) : ¬Disjoint E G:=by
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
  have front (w : List γ) (wl : cost p w≤K) (b : γ) (pb : p b+2*K+L₀≤W) : U' (push D b (L w)):=by
    refine ⟨w++[b],by simp;omega,?_⟩
    simp [push,L,image_image,DFA.evalFrom_of_append,Function.comp_def,DFA.evalFrom_cons]
  have rev (w : List γ) (wl : cost p w≤K) (b : γ) (pb : p b+2*K+L₀≤W) : V' (back D b (R w)):=
    ⟨b::w,by simp;omega,pre_cons _ _ _ _⟩
  have re (b : γ) (E : Finset I) : back D b (push D b E)=E:=back_push D perm b E
  have keep (b : γ) (pb : p b+2*K+L₀≤W) : push D b T=T:=by
    have revT : V' (back D b T):=by
      rcases tf with h|h <;> rw [h]
      · exact rev _ (by simp) b pb
      · exact rev _ vl b pb
    have ne : push D b (L [])≠push D b (L u):=by
      intro h
      exact ue ((re b _).symm.trans ((congrArg (back D b) h).trans (re b _)))
    have meet : ¬Disjoint (push D b (L [])) (push D b (L u)):=by
      obtain ⟨z,za,zb⟩:=not_disjoint_iff.mp (um u ul)
      exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem (fun i => D.step i b) za,mem_image_of_mem (fun i => D.step i b) zb⟩
    obtain ⟨Z,zh,_,one⟩:=center uc' vc ud' vd crossL (front [] (by simp) b pb)
      (front u ul b pb) ne meet hv hv' ve (vm v vl)
    have key:=one _ (extendU _ th) ft
    rw [←key] at zh
    have land : U (back D b T):=by
      rcases zh with h|h
      · rw [h,re];exact hu
      · rw [h,re];exact hu'
    have fixed:=uniq _ land revT
    exact back_inj D perm b (by rw [re,fixed])
  have proper : T≠univ:=by intro eq;rw [eq,card_univ] at tc;omega
  have less : W<3*K+L₀:=by
    by_contra! high
    obtain ⟨x,hx,b,out⟩:=full_can_leave D reach T (card_pos.mp (by omega)) proper
    exact out (keep b (by have := fp b;omega) ▸ (show D.step x b∈push D b T from mem_image_of_mem _ hx))
  have cheapKeep (b : γ) (bc : cheap b) : push D b T=T:=keep b (by have :=cp b bc;omega)
  have st : Stable D cheap T := fun i hi b bc =>
    (cheapKeep b bc) ▸ (show D.step i b∈push D b T from mem_image_of_mem _ hi)
  have eqL : L []=H:=by simp [L]
  have eqR : R []=F:=pre_nil D F
  have interH : ¬Disjoint H T:=eqL ▸ crossL _ _ (extendU _ hu) ft
  have interF : ¬Disjoint F T:=by rw [←eqR];exact fun d => crossL _ _ (extendU _ th) hv d.symm
  have sh : Stable D cheap H:=by
    intro i hi b bc
    by_cases same : L []=L [b]
    · have fixed : push D b H=H:=by simpa [push,L,DFA.evalFrom_cons] using same.symm
      exact fixed ▸ (show D.step i b∈push D b H from mem_image_of_mem _ hi)
    have bl : cost p [b]≤K:=by simp;exact fp b
    obtain ⟨Z,hz,_,one⟩:=center uc vc' ud vd' crossR hu ⟨[b],by omega,rfl⟩ same (um _ bl)
      (extendV _ hv) (extendV _ hv') ve (vm _ vl)
    rw [←one _ th (extendV _ ft)] at hz
    have ht' : H=T:=by
      rcases hz with h|h
      · exact eqL.symm.trans h.symm
      · have key : push D b H=T:=by rw [h];simp [push,L,DFA.evalFrom_cons]
        exact (re b H).symm.trans ((congrArg (back D b) (key.trans (cheapKeep b bc).symm)).trans (re b T))
    rw [ht'] at hi ⊢
    exact st _ hi b bc
  have sf : Stable D cheap F:=by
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
      · have key : back D b F=T:=by rw [h];simp [R,pre_cons]
        apply back_inj D perm b
        rw [key];exact ((congrArg (back D b) (cheapKeep b bc)).symm.trans (re b T)).symm
    rw [ft'] at hi ⊢
    exact st _ hi b bc
  exact ⟨less,(sameStable D nI cheap chain H T holes tc interH sh st).trans
    (sameStable D nI cheap chain F T forbid tc interF sf st).symm,sf⟩
theorem universal (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (nI : 5≤Fintype.card I) (p : γ→ℕ) (cheap : γ→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List γ, D.evalFrom i w=j)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List γ,cost p w≤3*K+L₀ ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F := by
  classical
  by_contra! fail
  exact (lt_irrefl _) (forced D perm nI p cheap L₀ K lk cp fp reach chain H F holes forbid _ (by omega) fail).1

end LongReturns.GenericHoles

namespace LongReturns.OrbitWindow
open Finset WeightedBallGrowth SaturatedRows ChromaticFive LowWord
variable {α Q I : Type} [Fintype I] [DecidableEq I]

def toll (K L : ℕ) := min (2*K+3*L) (3*K+L)

theorem turns (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I) (entry : ∀ q,M.step q a=e (c q))
    (big : 5≤Fintype.card I)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v)) :
    Turn M e (Fintype.card I-1) ((k+1)+(l+1)+(v.length+1)) ∧
    Turn M e (Fintype.card I-2) (toll (k+1) (l+1)+(v.length+1)) := by
  classical
  let D:=action M e c k
  let cheap (g : Letter α k):=g.val.length≤l
  have cp (g : Letter α k) (hg : cheap g) : fee g≤l+1 := Nat.add_le_add_right hg 1
  have fp (g : Letter α k) : fee g≤k+1 := Nat.add_le_add_right g.property 1
  have inj (g : Letter α k) : Function.Injective (fun i => D.step i g) := perm g.val g.property
  have grow := WeightedBallGrowth.grow D fee cheap (l+1) (k+1) (by omega) cp fp all chain
  let s:=ret M e c v
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by
    by_contra! avoid
    exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
  obtain ⟨x,y,xy,hit⟩:=coll
  have gate (i : I) : M.evalFrom (e i) (v++[a])=e (s i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have ff : ({x,y}:Finset I).card=2 := card_pair xy
  have get := fromAvoid M e D fee inj (realize M a e c entry k) _ s gate x y xy hit
  simp only [List.length_append,List.length_singleton] at get
  constructor
  · apply get
    intro H hh
    obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by omega)
    by_contra! none
    have proper : ({x,y}:Finset I)≠univ := by intro eq;rw [eq,card_univ] at ff;omega
    have into : Inside D fee (k+1+1*(l+1)) {i} {x,y} := by
      intro j hj w wl
      rw [mem_singleton.mp hj]
      have nh := none w (by omega)
      simp at nh
      simpa using (or_iff_not_imp_left.mpr nh)
    have low:=grow 1 _ _ (by simp) proper into
    rw [ff,card_singleton] at low
    omega
  · apply get
    intro H hh
    have two : H.card=2 := by omega
    obtain ⟨w,wl,clear⟩:=GenericHoles.moves D inj big fee _ _ (grow 1) (grow 2) H {x,y} two ff
    obtain ⟨z,zl,out⟩:=GenericHoles.universal D inj big fee cheap (l+1) (k+1) (by omega)
      cp fp all chain H {x,y} two ff
    by_cases short : cost fee w≤toll (k+1) (l+1)
    · exact ⟨w,short,clear⟩
    · exact ⟨z,by unfold toll at *;omega,out⟩

theorem bounds [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r : ℕ) (lo : 6≤r) (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v)) :
    (∃ z : List α,z.length≤1+3*(v.length+1)+(k+1)+(l+1)+toll (k+1) (l+1) ∧
      (univ.image (fun q => M.evalFrom q z)).card≤r-3) ∧
    PairIn M (r-3) (toll (k+1) (l+1)+(v.length+1)+1+(Fintype.card Q-(r-5))) := by
  obtain ⟨one,two⟩:=turns M a e c entry (by simp;omega) l k lk perm all chain v bad
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  obtain ⟨z,zl,small⟩:=prefixCost M a e c entry (by simp;omega) _ _ gate bad _ _ one two
  simp only [Fintype.card_fin,List.length_append,List.length_singleton] at zl small two
  refine ⟨⟨z,by omega,small⟩,?_⟩
  rw [show r-2=r-3+1 by omega] at two
  have q:=LowWord.localPrice M hs [a] (r-3) r (by omega) (by omega) (by omega) e c entry onto _ two
  rw [show min (r-3-1) (2*(r-3)+1-r)=r-5 by omega] at q
  exact q

end LongReturns.OrbitWindow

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

end LongReturns.SplitWindow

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
end LongReturns.SplitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem jointMenu {I : Type} [Fintype I] [DecidableEq I] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-Fintype.card I+1)
    (late : (Fintype.card Q-Fintype.card I)/2+1<v.length) :
    ∃ l k : ℕ,l≤k ∧ k<v.length ∧ Trans M e c k ∧ Two M e c l k ∧
      2*k+l≤Fintype.card Q-Fintype.card I+3 ∧
      v.length+l≤Fintype.card Q-Fintype.card I+2 := by
  classical
  let N := Fintype.card Q-Fintype.card I
  have ei : Function.Injective e := fun _ _ h => perm [] (by simp;omega) (congrArg c h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have start : Trans M e c (N/2+1) :=
    full M reach e c _ (by omega) (fun _ h => perm _ (by omega))
  have ex : ∃ k,Trans M e c k := ⟨_,start⟩
  let k := Nat.find ex
  have tr : Trans M e c k := Nat.find_spec ex
  have bound : k≤N/2+1 := Nat.find_min' ex start
  let l := min k (min (N+2-v.length) (N+3-2*k))
  have lk : l≤k := min_le_left _ _
  refine ⟨l,k,lk,by omega,tr,?_,by omega,by omega⟩
  by_cases eq : l=k
  · intro X Y xn xy yp sx _
    have xp : X≠univ := by
      intro all
      exact yp (eq_univ_of_forall (fun i => xy.1 (all ▸ mem_univ i)))
    obtain ⟨x,hx,a,out⟩ := full_can_leave _ tr X xn xp
    exact out (sx x hx a (a.property.trans eq.ge))
  by_cases strong : N<v.length-1+l
  · exact noChain M reach e c l k (v.length-1) lk (by omega) strong
      (fun _ h => perm _ (by omega)) ⟨v,bad⟩
  have prev : ¬ Trans M e c (k-1) := Nat.find_min ex (by omega)
  have inheritCut := SplitWindow.inherit M reach e c ei onto l (k-1) (by omega)
    (by omega) (fun _ h => perm _ (by omega)) prev
  intro X Y xn xy yp sx sy
  have closed (T : Finset I) (st : Stable (action M e c k) (fun u => u.val.length≤l) T) :
      SplitWindow.Closed (action M e c l) T := by
    intro i hi a
    exact st i hi ⟨a.val,a.property.trans lk⟩ a.property
  obtain ⟨x,hx⟩ := xn
  have hy := xy.1 hx
  rcases (inheritCut Y ⟨x,hy⟩ yp (closed _ sy)).2.2 X ⟨x,hx⟩
      (fun all => yp (eq_univ_of_forall (fun i => xy.1 (all ▸ mem_univ i)))) (closed _ sx) with same|other
  · exact xy.2 (by rw [same])
  · exact mem_compl.mp (show x∈Yᶜ from other ▸ hx) hy

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G Z : Type*}

theorem shortTest [Fintype Q] (M : DFA α Q) (P : Q → Prop)
    (both : ∃ i j, P i ∧ ¬P j) (x y : Q)
    (same : ∀ w : List α,w.length ≤ Fintype.card Q-2 →
      (P (M.evalFrom x w) ↔ P (M.evalFrom y w))) :
    ∀ w : List α,P (M.evalFrom x w) ↔ P (M.evalFrom y w) := by
  classical
  let view (n : ℕ) (q : Q) (w : List α) := w.length ≤ n ∧ P (M.evalFrom q w)
  let V (n : ℕ) := univ.image (view n)
  have seed : 2 ≤ (V 0).card := by
    obtain ⟨i,j,pi,pj⟩ := both
    apply one_lt_card.mpr
    refine ⟨view 0 i,mem_image_of_mem _ (mem_univ _),
      view 0 j,mem_image_of_mem _ (mem_univ _),?_⟩
    intro eq
    exact pj (((congrFun eq []).mp ⟨by simp,pi⟩).2)
  obtain ⟨n,small,stable⟩ : ∃ n ≤ Fintype.card Q-2,(V (n+1)).card ≤ (V n).card := by
    by_contra! rise
    have grow (j : ℕ) (jl : j ≤ Fintype.card Q-2+1) : j+2 ≤ (V j).card := by
      induction j with
      | zero => exact seed
      | succ j ih =>
        have prev := ih (by omega)
        have inc := rise j (by omega)
        omega
    have large := grow _ le_rfl
    have top : (V (Fintype.card Q-2+1)).card ≤ Fintype.card Q := card_image_le.trans (by simp)
    omega
  let trim (v : List α → Prop) (w : List α) := w.length ≤ n ∧ v w
  have back (q : Q) : trim (view (n+1) q) = view n q := by
    funext w
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.trans (Nat.le_succ _),h.2⟩⟩
  have im : (V (n+1)).image trim = V n := by
    simp only [V,image_image,Function.comp_def,back]
  have inj : Set.InjOn trim (V (n+1)) :=
    card_image_iff.mp (le_antisymm card_image_le (by rw [im];exact stable))
  have lift (p q : Q) (h : view n p = view n q) : view (n+1) p = view (n+1) q :=
    inj (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
      (by rw [back,back,h])
  have keep (p q : Q) (h : view n p = view n q) (a : α) :
      view n (M.step p a) = view n (M.step q a) := by
    funext w
    simpa only [view,List.length_cons,Nat.add_le_add_iff_right,DFA.evalFrom_cons] using
      congrFun (lift _ _ h) (a::w)
  have init : view n x = view n y := by
    funext w
    apply propext
    exact and_congr_right (fun h => same w (h.trans small))
  intro w
  have last : view n (M.evalFrom x w) = view n (M.evalFrom y w) := by
    induction w using List.reverseRecOn with
    | nil => exact init
    | append_singleton w a ih => rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];exact keep _ _ ih a
  simpa [view] using (congrFun last []).to_iff

theorem primeAction [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (f : I → Z) (split : ∃ i j,f i ≠ f j)
    (keep : ∀ i j,f i=f j → ∀ g,f (D.step i g)=f (D.step j g)) :
    Function.Injective f := by
  classical
  let fiber (z : Z) := univ.filter (fun i : I => f i=z)
  have le (i j : I) : (fiber (f i)).card ≤ (fiber (f j)).card := by
    obtain ⟨w,rfl⟩ := full i j
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      apply ih.trans
      rw [←card_image_of_injective _ (perm g)]
      apply card_le_card
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_univ _,keep x _ (mem_filter.mp hx).2 g⟩
  intro i j eq
  have div : (fiber (f i)).card ∣ Fintype.card I := by
    rw [←card_univ,card_eq_sum_card_image f univ]
    apply Finset.dvd_sum
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact dvd_of_eq (le_antisymm (le i x) (le x i))
  rcases prime.eq_one_or_self_of_dvd _ div with one|all
  · obtain ⟨x,hx⟩ := card_eq_one.mp one
    have val (y : I) (hy : f y=f i) : y=x :=
      mem_singleton.mp (hx ▸ (show y∈fiber (f i) from mem_filter.mpr ⟨mem_univ _,hy⟩))
    exact (val i rfl).trans (val j eq.symm).symm
  · have every : fiber (f i)=univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,all])
    have val (x : I) : f x = f i := (mem_filter.mp
      (show x∈fiber (f i) by rw [every];exact mem_univ _)).2
    obtain ⟨u,v,ne⟩ := split
    exact (ne ((val u).trans (val v).symm)).elim

theorem crossTail [Fintype I] [DecidableEq I] [Fintype Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty) (B : ℕ)
    (cross : ∀ x ∈ U,∀ y ∈ Uᶜ,Cheap M B (e x) (e y)) (x y : Q) :
    Cheap M (Fintype.card Q-2+1+B) x y := by
  classical
  let P (q : Q) := c q ∈ U
  have both : ∃ i j, P (e i) ∧ ¬P (e j) := by
    obtain ⟨p,hp⟩ := pos
    obtain ⟨q,hq⟩ := neg
    have onto := Finite.surjective_of_injective (perm [] (by simp))
    obtain ⟨i,rfl⟩ := onto p
    obtain ⟨j,rfl⟩ := onto q
    exact ⟨i,j,hp,mem_compl.mp hq⟩
  have join (w : List α) (wl : w.length ≤ Fintype.card Q-2)
      (ed : Cheap M B (e (c (M.evalFrom x w))) (e (c (M.evalFrom y w)))) :
      Cheap M (Fintype.card Q-2+1+B) x y := by
    obtain ⟨v,vl,hit⟩ := ed
    refine ⟨w++[a]++v,by simp;omega,?_⟩
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,DFA.evalFrom_nil,entry] using hit
  by_contra fail
  have eq (w : List α) (wl : w.length ≤ Fintype.card Q-2) :
      P (M.evalFrom x w) ↔ P (M.evalFrom y w) := by
    constructor
    · intro hx
      by_contra hy
      exact fail (join w wl (cross _ hx _ (mem_compl.mpr hy)))
    · intro hy
      by_contra hx
      exact fail (join w wl (Cheap.symm (cross _ hy _ (mem_compl.mpr hx))))
  obtain ⟨i,j,hi,hj⟩ := both
  have same := shortTest M P ⟨e i,e j,hi,hj⟩ x y eq
  let f (i : I) (w : List α) := P (M.evalFrom (e i) w)
  have split : ∃ i j,f i ≠ f j :=
    ⟨i,j,fun h => hj ((congrFun h []).mp hi)⟩
  have inj : Function.Injective f := by
    apply primeAction (action M e c k) prime (fun g => perm g.val g.property) full f split
    intro i j h g
    funext w
    simpa only [f,action,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] using
      congrFun h (g.val++a::w)
  have endeq : f (c x)=f (c y) := by
    funext w
    exact propext (by simpa only [f,DFA.evalFrom_cons,entry] using same (a::w))
  apply fail
  apply join [] (by simp)
  change Cheap M B (e (c x)) (e (c y))
  rw [inj endeq]
  exact Cheap.refl _ _ _

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G : Type*}

theorem primeEscape [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (P : I → Prop) (split : ∃ i j,P i ∧ ¬P j) (x y : I) (ne : x ≠ y) :
    ∃ w : List G,w.length ≤ Fintype.card I-2 ∧ ¬ (P (D.evalFrom x w) ↔ P (D.evalFrom y w)) := by
  by_contra! same
  let f (i : I) (w : List G) := P (D.evalFrom i w)
  obtain ⟨i,j,pi,pj⟩ := split
  have inj : Function.Injective f := by
    apply primeAction D prime perm full f ⟨i,j,fun h => pj ((congrFun h []).mp pi)⟩
    intro u v h g
    funext w
    exact congrFun h (g::w)
  exact ne (inj (funext fun w => propext (shortTest D P ⟨i,j,pi,pj⟩ x y same w)))

theorem reversedEscape [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (P : I → Prop) (split : ∃ i j,P i ∧ ¬P j) (x y : I) (ne : x ≠ y) :
    ∃ u v : I, ¬ (P u ↔ P v) ∧ ∃ w : List G,w.length ≤ Fintype.card I-2 ∧
      D.evalFrom u w=x ∧ D.evalFrom v w=y := by
  classical
  let g (a : G) := Equiv.ofBijective (fun i => D.step i a)
    ⟨perm a,Finite.surjective_of_injective (perm a)⟩
  let R : DFA G I := ⟨fun i a => (g a).symm i,D.start,Set.univ⟩
  have rev (w : List G) (i : I) : R.evalFrom (D.evalFrom i w) w.reverse=i := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      rw [List.reverse_cons,DFA.evalFrom_cons,DFA.evalFrom_of_append,ih]
      exact (g a).symm_apply_apply i
  have fwd (w : List G) (i : I) : D.evalFrom (R.evalFrom i w) w.reverse=i := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      rw [List.reverse_cons,DFA.evalFrom_cons,DFA.evalFrom_of_append,ih]
      exact (g a).apply_symm_apply i
  have all (i j : I) : ∃ w : List G,R.evalFrom i w=j := by
    obtain ⟨w,rfl⟩ := full j i
    exact ⟨w.reverse,rev w j⟩
  obtain ⟨w,wl,h⟩ := primeEscape R prime (fun a => (g a).symm.injective) all P split x y ne
  exact ⟨_,_,h,w.reverse,by simpa using wl,fwd w x,fwd w y⟩

theorem pullEdge (M : DFA α Q) (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ) (w : List (Letter α k)) (B : ℕ)
    (i j : I) (ed : Cheap M B (e ((action M e c k).evalFrom i w))
      (e ((action M e c k).evalFrom j w))) :
    Cheap M (B+w.length*(k+1)) (e i) (e j) := by
  induction w generalizing i j with
  | nil => simpa using ed
  | cons u w ih =>
    obtain ⟨v,vl,eff⟩ := ih _ _ (show Cheap M B
      (e ((action M e c k).evalFrom ((action M e c k).step i u) w))
      (e ((action M e c k).evalFrom ((action M e c k).step j u) w)) from ed)
    have ul := u.property
    refine ⟨u.val++a::v,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simpa only [action,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] using eff

theorem crossSeed [Fintype I] [DecidableEq I] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (i j : I) (ne : i ≠ j) (ed : Cheap M B (e i) (e j)) :
    ∃ x ∈ U,∃ y ∈ Uᶜ,Cheap M (B+(Fintype.card I-2)*(k+1)) (e x) (e y) := by
  obtain ⟨p,hp⟩ := pos
  obtain ⟨q,hq⟩ := neg
  obtain ⟨u,v,diff,w,wl,ux,vy⟩ := reversedEscape (action M e c k) prime
    (fun a => perm a.val a.property) full (fun i => i∈U) ⟨p,q,hp,mem_compl.mp hq⟩ i j ne
  have hit : Cheap M (B+(Fintype.card I-2)*(k+1)) (e u) (e v) := by
    obtain ⟨z,zl,ze⟩ := pullEdge M a e c entry k w B u v (by rw [ux,vy];exact ed)
    exact ⟨z,zl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _),ze⟩
  by_cases h : u∈U
  · exact ⟨u,h,v,mem_compl.mpr (fun t => diff (iff_of_true h t)),hit⟩
  · exact ⟨v,by by_contra miss; exact diff (iff_of_false h miss),u,mem_compl.mpr h,Cheap.symm hit⟩

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth
variable {α Q I G Z : Type*}

private theorem projectDiv (A : DFA G Z) (D : DFA G I)
    (X : Finset Z) (Y : Finset I) (f : Z → I)
    (step : ∀ z g, f (A.step z g) = D.step (f z) g)
    (perm : ∀ g, Function.Injective (fun z => A.step z g))
    (st : ∀ z∈X,∀ g,A.step z g ∈ X)
    (sub : ∀ z∈X, f z ∈ Y)
    (pos : Y.Nonempty)
    (full : ∀ i∈Y,∀ j∈Y,∃ w : List G,D.evalFrom i w=j) :
    Y.card ∣ X.card := by
  classical
  let part (i : I) := X.filter (fun z => f z=i)
  have move (i j : I) (r : ∃ w : List G,D.evalFrom i w=j) :
      (part i).card ≤ (part j).card := by
    obtain ⟨w,rfl⟩ := r
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      apply ih.trans
      rw [←card_image_of_injective _ (perm g)]
      apply card_le_card
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨xx,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨st x xx g,by rw [step,eq];rfl⟩
  obtain ⟨u,hu⟩ := pos
  refine ⟨(part u).card,?_⟩
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=Y) (f:=f) (fun z hz => sub z hz)]
  exact sum_const_nat (fun i hi =>
    le_antisymm (move i u (full i hi u hu)) (move u i (full u hu i hi)))

theorem productOrbit [Fintype I] (D : DFA G I) (U V : Finset I)
    (cop : Nat.Coprime U.card V.card)
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (stU : ∀ i∈U,∀ g,D.step i g∈U)
    (stV : ∀ j∈V,∀ g,D.step j g∈V)
    (fullU : ∀ i∈U,∀ j∈U,∃ w : List G,D.evalFrom i w=j)
    (fullV : ∀ i∈V,∀ j∈V,∃ w : List G,D.evalFrom i w=j)
    (i : I) (hi : i∈U) (j : I) (hj : j∈V) (x : I) (hx : x∈U) (y : I) (hy : y∈V) :
    ∃ w : List G,w.length ≤ U.card*V.card-1 ∧ D.evalFrom i w=x ∧ D.evalFrom j w=y := by
  classical
  let A : DFA G (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(i,j),Set.univ⟩
  have ap (g : G) : Function.Injective (fun t => A.step t g) := by
    intro u v eq
    exact Prod.ext (perm g (congrArg Prod.fst eq)) (perm g (congrArg Prod.snd eq))
  let X := univ.filter (fun t => ∃ w : List G,A.evalFrom (i,j) w=t)
  have initial : (i,j)∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have st (z : I×I) (hz : z∈X) (g : G) : A.step z g∈X := by
    obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have stays (w : List G) : A.evalFrom (i,j) w∈U ×ˢ V := by
    induction w using List.reverseRecOn with
    | nil => exact mem_product.mpr ⟨hi,hj⟩
    | append_singleton w g ih =>
      obtain ⟨p,q⟩ := mem_product.mp ih
      rw [DFA.evalFrom_of_append]
      exact mem_product.mpr ⟨stU _ p g,stV _ q g⟩
  have sub : X ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
    exact stays w
  have ux := projectDiv A D X U Prod.fst (fun _ _ => rfl) ap st
    (fun _ hz => (mem_product.mp (sub hz)).1) ⟨i,hi⟩ fullU
  have vx := projectDiv A D X V Prod.snd (fun _ _ => rfl) ap st
    (fun _ hz => (mem_product.mp (sub hz)).2) ⟨j,hj⟩ fullV
  have eq : X = U ×ˢ V := eq_of_subset_of_card_le sub (by
    rw [card_product]
    exact Nat.le_of_dvd (card_pos.mpr ⟨_,initial⟩) (cop.mul_dvd_of_dvd_of_dvd ux vx))
  have hit : (x,y)∈X := by rw [eq];exact mem_product.mpr ⟨hx,hy⟩
  obtain ⟨v,vh⟩ := (mem_filter.mp hit).2
  obtain ⟨w,out,wl⟩ := LongReturns.short_exit A (i,j) (X.erase (x,y))
    ⟨v,by rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hit,eq,card_product] at wl
  have endeq : A.evalFrom (i,j) w=(x,y) := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,w,rfl⟩⟩)
  have forms (w : List G) : A.evalFrom (i,j) w = (D.evalFrom i w,D.evalFrom j w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih => simp only [DFA.evalFrom_of_append,ih];rfl
  rw [forms] at endeq
  exact ⟨w,wl,Prod.mk.inj endeq⟩

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth
variable {α Q I : Type*}

theorem twoTail [Fintype I] [DecidableEq I] [Fintype Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (l : ℕ) (lk : l≤k)
    (stable : Stable (action M e c k) (fun u => u.val.length≤l) U)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action M e c k) (fun u => u.val.length≤l) X →
      Stable (action M e c k) (fun u => u.val.length≤l) Y → False)
    (B : ℕ) (i j : I) (ne : i ≠ j) (ed : Cheap M B (e i) (e j)) (x y : Q) :
    Cheap M (Fintype.card Q-2+1+(B+(Fintype.card I-2)*(k+1)+(U.card*Uᶜ.card-1)*(l+1))) x y := by
  classical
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
        (by rw [card_univ,h])))) prime).symm
  obtain ⟨p,ph,q,qh,hit⟩ := crossSeed M a e c entry prime k perm full U pos neg B i j ne ed
  apply crossTail M a e c entry prime k perm full U pos neg _ _ x y
  intro r rh t th
  obtain ⟨w,wl,u,v⟩ := productOrbit D U Uᶜ cop
    (fun g => perm g.val (g.property.trans lk)) (short _ stable) (short _ dual)
    (inside _ up stable) (inside _ vp dual) r rh t th p ph q qh
  obtain ⟨z,zl,ze⟩ := pullEdge M a e c entry l w (B+(Fintype.card I-2)*(k+1)) r t
    (by change Cheap M _ (e (D.evalFrom r w)) (e (D.evalFrom t w));rw [u,v];exact hit)
  exact ⟨z,zl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _),ze⟩
end LongReturns.OrbitWindow

namespace LongReturns.PrimeGate
open Finset DefectOneConnectivity
variable {γ I : Type*} [Fintype I]

omit [Fintype I] in
theorem regular [DecidableEq I] (D : DFA γ I)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (B : Finset (Finset I))
    (closed : ∀ a,∀ X∈B,X.image (fun i => D.step i a)∈B) :
    ∃ d : ℕ,∀ i : I,(B.filter (fun X => i∈X)).card=d := by
  let c (i : I) := B.filter (fun X => i∈X)
  have mono (i : I) (w : List γ) : (c i).card≤(c (D.evalFrom i w)).card := by
    induction w generalizing i with
    | nil => exact le_rfl
    | cons a w ih =>
      let f := fun i => D.step i a
      have sub : (c i).image (Finset.image f) ⊆ c (f i) := by
        intro Y hY
        obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
        obtain ⟨xB,ix⟩ := mem_filter.mp hX
        exact mem_filter.mpr ⟨closed a X xB,mem_image_of_mem _ ix⟩
      have m := card_le_card sub
      rw [card_image_of_injective _ (Finset.image_injective (perm a))] at m
      exact m.trans (ih _)
  refine ⟨(c D.start).card,fun i => ?_⟩
  obtain ⟨w,hw⟩ := reach i D.start
  obtain ⟨v,hv⟩ := reach D.start i
  exact le_antisymm (hw ▸ mono i w) (hv ▸ mono D.start v)

theorem sync (D : DFA γ I) (s : I → I)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (singular : ¬Function.Injective s) (prime : Nat.Prime (Fintype.card I)) :
    (withGate D s).IsSynchronizing := by
  classical
  let M := withGate D s
  let row (w : List (Option γ)) := fun i => M.evalFrom i w
  let F := univ.filter (fun X : Finset I => ∃ w,univ.image (row w)=X)
  have mem (w : List (Option γ)) : univ.image (row w)∈F :=
    mem_filter.mpr ⟨mem_univ _,w,rfl⟩
  obtain ⟨X,hX,least⟩ := F.exists_min_image Finset.card ⟨_,mem []⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp hX).2
  let B := F.filter (fun Y => Y.card=X.card)
  have xb : X∈B := mem_filter.mpr ⟨hX,rfl⟩
  have fits (Y : Finset I) (hy : Y∈B) (w : List (Option γ)) :
      Y.image (row w)∈F := by
    obtain ⟨u,rfl⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
    simpa only [row,image_image,Function.comp_def,DFA.evalFrom_of_append] using mem (u++w)
  have closed (a : γ) (Y : Finset I) (hy : Y∈B) :
      Y.image (fun i => D.step i a)∈B := by
    exact mem_filter.mpr ⟨fits Y hy [some a],
      (card_image_of_injective _ (perm a)).trans (mem_filter.mp hy).2⟩
  obtain ⟨d,uniform⟩ := regular D perm reach B closed
  have count : B.card*X.card=Fintype.card I*d := by
    rw [←Finset.sum_card uniform]
    simpa using (sum_congr (rfl : B=B) (fun Y hy => (mem_filter.mp hy).2)).symm
  let z := row v D.start
  let T := univ.filter (fun i => row v i=z)
  have meet (Y : Finset I) (hy : Y∈B) : (T∩Y).card=1 := by
    have sub : Y.image (row v) ⊆ X := by
      rw [←hv]
      exact image_subset_image (subset_univ _)
    have eq : Y.image (row v)=X := eq_of_subset_of_card_le sub (least _ (fits _ hy v))
    have inj := injOn_of_card_image_eq (show (Y.image (row v)).card=Y.card by
      rw [eq,(mem_filter.mp hy).2])
    have zX : z∈X := hv ▸ mem_image_of_mem _ (mem_univ D.start)
    obtain ⟨x,hx,fx⟩ := mem_image.mp (show z∈Y.image (row v) from eq ▸ zX)
    have sing : T∩Y={x} := by
      ext y
      rw [mem_inter,mem_singleton]
      exact ⟨fun h => inj h.2 hx (((mem_filter.mp h.1).2).trans fx.symm),
        fun h => h.symm ▸ (show x∈T ∧ x∈Y from ⟨mem_filter.mpr ⟨mem_univ _,fx⟩,hx⟩)⟩
    rw [sing,card_singleton]
  have countT : B.card=T.card*d := by
    rw [←Finset.sum_card_inter (s:=T) (fun i _ => uniform i)]
    simpa using (sum_congr (rfl : B=B) meet).symm
  have dp : 0<d := by
    have pos := card_pos.mpr (show B.Nonempty from ⟨X,xb⟩)
    by_contra! small
    rw [show d=0 by omega,Nat.mul_zero] at countT
    omega
  have dvd : X.card ∣ Fintype.card I := by
    refine ⟨T.card,Nat.eq_of_mul_eq_mul_right dp ?_⟩
    rw [←count,countT]
    ring
  have one : X.card=1 := (prime.eq_one_or_self_of_dvd _ dvd).resolve_right (by
    intro full
    have low : X.card≤(univ.image s).card := least _ (mem [none])
    have eq : (univ.image s).card=(univ : Finset I).card :=
      le_antisymm card_image_le (by rw [card_univ,←full];exact low)
    exact singular (by simpa [Set.injOn_univ] using (card_image_iff.mp eq)))
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  refine ⟨v,x,fun i => ?_⟩
  have h : row v i∈X := hv ▸ mem_image_of_mem _ (mem_univ i)
  rw [hx] at h
  exact mem_singleton.mp h

end LongReturns.PrimeGate

namespace LongReturns.PrimeGate
open Finset DefectOneConnectivity ChromaticFive WeightedBallGrowth
variable {γ α Q : Type*}

private def fuel (r K S n : ℕ) := n*K+(n/r)*(S-K)

private theorem spend (r K S n m : ℕ) (pos : 0<r) (ks : K≤S) (less : m<n) :
    K+fuel r K S m≤fuel r K S n ∧
    (r∣n → S+fuel r K S m≤fuel r K S n) := by
  unfold fuel
  have short := Nat.mul_le_mul_right K (show m+1≤n by omega)
  rw [Nat.succ_mul] at short
  constructor
  · have := Nat.mul_le_mul_right (S-K) (show m/r≤n/r from Nat.div_le_div_right less.le)
    omega
  · intro div
    have v : m/r+1≤n/r := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.div_mul_cancel div];exact less)
    have := Nat.mul_le_mul_right (S-K) v
    rw [Nat.succ_mul] at this
    omega

theorem pairOdd {I : Type*} [Fintype I] (prime : Nat.Prime (Fintype.card I)) (odd : 2<Fintype.card I)
    (M : DFA α Q) (e : I → Q) (D : DFA γ I)
    (p : γ → ℕ) (K S : ℕ) (ks : K≤S) (cheap : ∀ a,p a≤K)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (raw : ∀ w : List γ,∃ t : List α,t.length≤cost p w ∧ ∀ i,M.evalFrom (e i) t=e (D.evalFrom i w))
    (h : List α) (hl : h.length≤S) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (singular : ¬Function.Injective s) (x y : I) : Cheap M (((Fintype.card I).choose 2)*K+(((Fintype.card I).choose 2)/(Fintype.card I))*(S-K)) (e x) (e y) := by
  classical
  let r := Fintype.card I
  let bad (B : ℕ) (i j : I) := ¬Cheap M B (e i) (e j)
  let U := (univ : Finset (I)).powersetCard 2
  let E (B : ℕ) := U.filter (fun Z => ∀ i∈Z,∀ j∈Z,i≠j → bad B i j)
  have size (B : ℕ) (Z) (hz : Z∈E B) : Z.card=2 :=
    (mem_powersetCard.mp (mem_filter.mp hz).1).2
  have edge (B : ℕ) (i j : I) : ({i,j} : Finset (I))∈E B ↔ bad B i j := by
    constructor
    · intro hZ
      have ne : i≠j := by
        intro eq
        have z := size B _ hZ
        simp [eq] at z
      exact (mem_filter.mp hZ).2 i (by simp) j (by simp) ne
    · intro b
      have ne : i≠j := fun eq => b (by rw [eq];exact Cheap.refl _ _ _)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,?_⟩
      intro a ha t ht atne
      simp only [mem_insert,mem_singleton] at ha ht
      rcases ha with rfl|rfl <;> rcases ht with rfl|rfl
      · exact (atne rfl).elim
      · exact b
      · exact fun h => b h.symm
      · exact (atne rfl).elim
  have gain (B C : ℕ) (f : I → I) (t : List α) (tl : t.length≤C)
      (act : ∀ i,M.evalFrom (e i) t=e (f i)) (i j : I) (b : bad B i j)
      (good : Cheap M B (e (f i)) (e (f j))) : (E (B+C)).card<(E B).card := by
    obtain ⟨v,vl,eq⟩ := good
    have ok : Cheap M (B+C) (e i) (e j) := by
      refine ⟨t++v,by rw [List.length_append];omega,?_⟩
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,eq]
    apply card_lt_card
    constructor
    · intro Z hZ
      obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (size _ _ hZ)
      apply (edge _ _ _).mpr
      rintro ⟨w,wl,we⟩
      exact (edge _ _ _).mp hZ ⟨w,by omega,we⟩
    · exact fun sub => (edge _ i j).mp (sub ((edge _ i j).mpr b)) ok
  obtain ⟨resetWord,z,reset⟩ := sync D s perm reach singular prime
  have done (n B : ℕ) (eqn : (E B).card=n) :
      Cheap M (B+fuel r K S n) (e x) (e y) := by
    induction n using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases ok : Cheap M B (e x) (e y)
      · obtain ⟨w,wl,we⟩ := ok
        exact ⟨w,by omega,we⟩
      have advance (C : ℕ) (less : (E (B+C)).card<n)
          (budget : C+fuel r K S (E (B+C)).card≤fuel r K S n) :
          Cheap M (B+fuel r K S n) (e x) (e y) := by
        obtain ⟨w,wl,we⟩ := ih _ less (B+C) rfl
        exact ⟨w,by omega,we⟩
      by_cases stable : ∀ a : γ,∀ i j,bad B i j → bad B (D.step i a) (D.step j a)
      swap
      · push Not at stable
        obtain ⟨a,i,j,b,good⟩ := stable
        obtain ⟨t,tl,act⟩ := raw [a]
        have bound : t.length≤K := tl.trans (by simpa using cheap a)
        have less := (gain B K (fun i => D.step i a) t bound act i j b (not_not.mp good)).trans_eq eqn
        exact advance K less (spend r K S n _ prime.pos ks less).1
      have closed (a : γ) (Z) (hZ : Z∈E B) : Z.image (fun i => D.step i a)∈E B := by
        obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (size _ _ hZ)
        rw [image_insert,image_singleton]
        exact (edge _ _ _).mpr (stable a i j ((edge _ _ _).mp hZ))
      obtain ⟨d,uniform⟩ := regular D perm reach (E B) closed
      have cnt : (E B).card*2=Fintype.card I*d := by
        have t := Finset.sum_card uniform
        rw [←t]
        simpa using (sum_congr (rfl : E B=E B) (size B)).symm
      have escape : ∃ i j,bad B i j ∧ Cheap M B (e (s i)) (e (s j)) := by
        by_contra! no
        let A := withGate D s
        have always (w : List (Option γ)) (i j : I) (b : bad B i j) :
            bad B (A.evalFrom i w) (A.evalFrom j w) := by
          induction w generalizing i j with
          | nil => exact b
          | cons a w ih =>
            cases a with
            | none => exact ih _ _ (no i j b)
            | some a => exact ih _ _ (stable a i j b)
        have impossible := always resetWord x y ok
        unfold A at impossible
        rw [reset,reset] at impossible
        exact impossible (Cheap.refl _ _ _)
      obtain ⟨i,j,b,good⟩ := escape
      have less := (gain B S s h hl gate i j b good).trans_eq eqn
      have dv : r ∣ n*2 := ⟨d,by rw [←eqn];exact cnt⟩
      have dvn := (prime.dvd_mul.mp dv).resolve_right (fun h => (Nat.not_le.mpr odd) (Nat.le_of_dvd (by decide) h))
      exact advance S less ((spend r K S n _ prime.pos ks less).2 dvn)
  have total : (E 0).card≤(Fintype.card I).choose 2 := by
    apply (card_le_card (filter_subset _ U)).trans
    unfold U
    rw [card_powersetCard,card_univ]
  obtain ⟨w,wl,we⟩ := done _ 0 rfl
  have a := Nat.mul_le_mul_right K total
  have b := Nat.mul_le_mul_right (S-K) (Nat.div_le_div_right (c:=r) total)
  rw [Nat.zero_add] at wl
  exact ⟨w,wl.trans (Nat.add_le_add a b),we⟩
end LongReturns.PrimeGate

namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth ChromaticFive
variable {α Q : Type} [Fintype Q]

def lastFee (n S K L : ℕ) := max (18*L+3*S+1) (n-1+S+5*K+11*L)
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def price (n d k : ℕ) :=
  let S:=d+1
  let K:=k+1
  let L:=radius n 7 d+1
  6*S+K+L+3*toll K L+3*n+lastFee n S K L

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def cap (n : ℕ) := if n≤21 then n+379 else if n=22 then 439 else 11*((n-7)/2+1)+18*n-34
def Exceptional (M : DFA α Q) (a : α) (u l d D k : ℕ) :=
  ∃ (e : Fin 7→Q) (c : Q→Fin 7),Function.Injective e ∧ Function.Surjective c ∧
    (∀ q,M.step q a=e (c q)) ∧
    ∃ v : List α,¬Function.Injective (ret M e c v) ∧ d≤v.length ∧ v.length≤D ∧
    (∀ w : List α,w.length<v.length → Function.Injective (ret M e c w)) ∧
    ¬Trans M e c k ∧ u≤Fintype.card Q ∧ Fintype.card Q≤l ∧
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤11*D+18*Fintype.card Q-34)
end LongReturns.OrbitWindow

namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
abbrev J := Fin 7
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.SplitWindow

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
def Clique (M : DFA α Q) (e : I→Q) (B : ℕ) (W : Finset I) :=
  ∀ x∈W,∀ y∈W,Cheap M B (e x) (e y)

def Cross (M : DFA α Q) (e : I→Q) (B : ℕ) (W : Finset I) :=
  ∃ x∈W,∃ y∈Wᶜ,Cheap M B (e x) (e y)
end LongReturns.SplitWindow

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
variable [Fintype Q]
end LongReturns.SplitWindow

namespace LongReturns.RankSplice
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem assemble {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r n : ℕ) (size : Fintype.card Q=n)
    (rank : (univ.image (fun x => M.step x a)).card≤r) (f B : ℕ → ℕ) (C : ℕ)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=r →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → r≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤f (Fintype.card I))
    (small : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card≤r-1 → r-1≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤B (Fintype.card I))
    (top : f n≤C) (topB : B n≤C)
    (middle : ∀ m,m<n → r ≤ m → f m+1≤C)
    (lower : ∀ m,m<n → r-1 ≤ m → B m+1+r*(n-m)≤C)
    (tiny : 2^(r-2)+1+r*n≤C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤C := by
  classical
  have short {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I) (syncD : D.IsSynchronizing)
      (lt : Fintype.card I<r-1) :
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤2^(r-2) := by
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power D syncD
    exact ⟨w,hw,b.trans (Nat.pow_le_pow_right (by decide) (show Fintype.card I≤r-2 by omega))⟩
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases all : (univ.image (fun x => M.step x a)).card=r
    · obtain ⟨w,hw,wl⟩ := hard M hs all connected
        (all ▸ (univ.image (fun x => M.step x a)).card_le_univ)
      rw [size] at wl
      exact ⟨w,hw,wl.trans top⟩
    by_cases big : r-1≤Fintype.card Q
    · obtain ⟨w,hw,wl⟩ := small M hs (by omega) big
      rw [size] at wl
      exact ⟨w,hw,wl.trans topB⟩
    obtain ⟨w,hw,wl⟩ := short M hs (by omega)
    exact ⟨w,hw,by omega⟩
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply connected
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun x => M.step x a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤r := count ▸ (card_le_card sub).trans rank
  have cardD : Fintype.card D=D.card := Fintype.card_coe _
  by_cases all : U.card=r
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [count,all];exact rank)
    have enter (x : Q) : M.step x a∈D := by
      have mem : M.step x a∈F := mem_image_of_mem _ (mem_univ x)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have ge : r≤Fintype.card D := all ▸ U.card_le_univ
    obtain ⟨w,⟨y,hy⟩,b⟩ := hard R syncD all reachD ge
    have upper := middle _ (by omega) ge
    refine ⟨a::w,⟨y.val,fun x => ?_⟩,by rw [List.length_cons];omega⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step x a,enter x⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧
      1+r*(Fintype.card Q-D.card)+w.length≤C := by
    by_cases ge : r-1≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := small R syncD (by change U.card≤r-1;omega) ge
      have upper := lower _ (by omega) ge
      rw [cardD] at upper b
      exact ⟨w,hw,by rw [size];omega⟩
    obtain ⟨w,hw,b⟩ := short R syncD (by omega)
    have cost := Nat.mul_le_mul_left r (Nat.sub_le n D.card)
    exact ⟨w,hw,by rw [size];omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] r rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

end LongReturns.RankSplice

namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def sevenBound (n : ℕ) := (47*n-123)/2
def eightBound (n : ℕ) := max ((73*n-244)/2) ((176*n-437)/5)
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def nineBound (n : ℕ) := max ((110*n-450)/2) ((267*n-876)/5)
def tenBound (n : ℕ) := max ((161*n-776)/2) ((387*n-1543)/5)
end LongReturns.OrbitWindow

namespace LongReturns.CommonCore
open Finset ChromaticFive
variable {I : Type*} [DecidableEq I]
theorem hajnal (R : I → I → Prop) (k : ℕ)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    (F : Finset (Finset I)) (non : F.Nonempty)
    (good : ∀ X∈F,X.card=k ∧ Independent R X) :
    ∃ C U : Finset I, (∀ i,i∈C ↔ ∀ X∈F,i∈X) ∧
      (∀ i,i∈U ↔ ∃ X∈F,i∈X) ∧ 2*k≤C.card+U.card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (not_nonempty_empty non).elim
  | @insert X F fresh ih =>
    obtain ⟨size,ind⟩ := good X (mem_insert_self _ _)
    by_cases prev : F.Nonempty
    swap
    · have eq : F=∅ := not_nonempty_iff_eq_empty.mp prev
      subst F
      exact ⟨X,X,by simp,by simp,by omega⟩
    have older (Y) (hY : Y∈F) := good Y (mem_insert_of_mem hY)
    obtain ⟨C,U,all,someIn,large⟩ := ih prev older
    have sub : C⊆U := by
      obtain ⟨Y,hY⟩ := prev
      exact fun i hi => (someIn i).mpr ⟨Y,hY,(all i).mp hi Y hY⟩
    have mixed : Independent R (C ∪ (X ∩ U)) := by
      intro i hi j hj ne
      have inside : C ∪ (X ∩ U) ⊆ U := union_subset sub inter_subset_right
      rcases mem_union.mp hi with ci|xi
      · obtain ⟨Y,hY,yj⟩ := (someIn j).mp (inside hj)
        exact (older Y hY).2 i ((all i).mp ci Y hY) j yj ne
      rcases mem_union.mp hj with cj|xj
      · obtain ⟨Y,hY,yi⟩ := (someIn i).mp (mem_inter.mp xi).2
        exact (older Y hY).2 i yi j ((all j).mp cj Y hY) ne
      exact ind i (mem_inter.mp xi).1 j (mem_inter.mp xj).1 ne
    have upper := cap _ mixed
    have same : C ∩ (X ∩ U)=C ∩ X := by
      ext i
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sub h.1⟩⟩
    have left := card_union_add_card_inter C (X ∩ U)
    rw [same] at left
    have right := card_union_add_card_inter X U
    refine ⟨C ∩ X,X ∪ U,?_,?_,by omega⟩
    · intro i
      simp only [mem_inter,all,forall_mem_insert,and_comm]
    · intro i
      simp only [mem_union,someIn,exists_mem_insert]

end LongReturns.CommonCore

namespace LongReturns.OddCycle
open Finset
variable {I : Type} {R : I→I→Prop} {n m : ℕ} {x y z : I}

def Walk (R : I→I→Prop) (n : ℕ) (x y : I) : Prop :=
  ∃ f : ℕ→I,f 0=x ∧ f n=y ∧ ∀ i,i<n → R (f i) (f (i+1))

theorem Walk.nil (x : I) : Walk R 0 x x := ⟨fun _ => x,rfl,rfl,by simp⟩

theorem Walk.one (h : R x y) : Walk R 1 x y := by
  refine ⟨fun i => if i=0 then x else y,by simp,by simp,?_⟩
  intro i hi
  simpa [show i=0 by omega] using h

theorem Walk.rev (sym : ∀ i j,R i j → R j i) (p : Walk R n x y) : Walk R n y x := by
  obtain ⟨f,h₁,h₂,h⟩:=p
  refine ⟨fun i => f (n-i),by simpa,by simpa,?_⟩
  intro i hi
  apply sym
  have adj:=h (n-(i+1)) (by omega)
  rwa [show n-(i+1)+1=n-i by omega] at adj

theorem Walk.cat (p : Walk R n x y) (q : Walk R m y z) : Walk R (n+m) x z := by
  obtain ⟨f,fx,fy,fe⟩:=p
  obtain ⟨g,gy,gz,ge⟩:=q
  let t (i : ℕ) := if i≤n then f i else g (i-n)
  have a (i : ℕ) (h : i≤n) : t i=f i := if_pos h
  have b (i : ℕ) (h : n≤ i) : t i=g (i-n) := by
    by_cases eq : i=n
    · subst i;rw [a n le_rfl,Nat.sub_self,fy,gy]
    exact if_neg (by omega)
  refine ⟨t,(a _ (by omega)).trans fx,by rw [b _ (by omega),Nat.add_sub_cancel_left,gz],?_⟩
  intro i hi
  by_cases small : i<n
  · rw [a _ (by omega),a _ (by omega)]
    exact fe _ small
  · rw [b _ (by omega),b _ (by omega),show i+1-n=i-n+1 by omega]
    exact ge _ (by omega)

def ClosedOdd (R : I→I→Prop) (n : ℕ) := n%2=1 ∧ ∃ i,Walk R n i i

theorem color (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (no : ∀ n, ¬ ClosedOdd R n) :
    ∃ col : I→Fin 2,∀ i j,R i j → col i≠col j := by
  classical
  let S : Setoid I := {
    r := fun i j => ∃ n,Walk R n i j
    iseqv := ⟨fun i => ⟨0,.nil i⟩,
      fun h => by obtain ⟨n,p⟩:=h;exact ⟨n,p.rev sym⟩,
      fun p q => by obtain ⟨n,p⟩:=p;obtain ⟨m,q⟩:=q;exact ⟨_,p.cat q⟩⟩ }
  let base (i : I) := (Quotient.mk S i).out
  have ex (i : I) : ∃ n,Walk R n (base i) i := Quotient.exact (Quotient.out_eq (Quotient.mk S i))
  choose d path using ex
  refine ⟨fun i => ⟨d i%2,by omega⟩,?_⟩
  intro i j adj eq
  have same : base i=base j := congrArg Quotient.out (Quotient.sound (s:=S) (a:=i) (b:=j)
    (show ∃ n,Walk R n i j from ⟨1,.one adj⟩))
  have back:= (path j).rev sym
  rw [←same] at back
  apply no (d i+1+d j)
  have h : d i%2=d j%2 := congrArg Fin.val eq
  exact ⟨by omega,base i,((path i).cat (.one adj)).cat back⟩

theorem simple (R : I→I→Prop) (n : ℕ) (hn : ClosedOdd R n) (short : ∀ m,m<n → ¬ClosedOdd R m) :
    ∃ f : ℕ→I,f n=f 0 ∧ (∀ i,i<n → R (f i) (f (i+1))) ∧
      Function.Injective (fun i : Fin n => f i.val) := by
  obtain ⟨odd,x,f,ha,hb,h⟩:=hn
  have part (i j : ℕ) (ij : i≤j) (jn : j≤n) : Walk R (j-i) (f i) (f j) := by
    refine ⟨fun b => f (i+b),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro b bh
    exact h _ (by omega)
  have ne (i j : ℕ) (ij : i<j) (jn : j<n) (eq : f i=f j) : False := by
    have mid := part i j ij.le jn.le
    rw [eq] at mid
    by_cases even : (j-i)%2=1
    · exact short _ (by show j-i<n;omega) ⟨even,_,mid⟩
    have left := part 0 i (by omega) (by omega)
    have right := part j n jn.le le_rfl
    rw [eq,ha] at left
    rw [hb] at right
    exact short (i-0+(n-j)) (by omega) ⟨by omega,x,left.cat right⟩
  refine ⟨f,hb.trans ha.symm,h,?_⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with ij|eq'|ji
  · exact (ne _ _ ij j.isLt eq).elim
  · exact Fin.ext eq'
  · exact (ne _ _ ji i.isLt eq.symm).elim

theorem extend (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (X : Finset I) (k : ℕ) (ev : k%2=0) (size : X.card≤k+2)
    (proper : ∀ Y : Finset I,Y⊆X → Y.card≤k+1 →
      ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j) :
    ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
  classical
  let E (i j : X) := R i.val j.val
  have no : ¬ ∃ n,ClosedOdd E n := by
    intro ex
    let n := Nat.find ex
    have hn : ClosedOdd E n:=Nat.find_spec ex
    obtain ⟨f,endp,adj,inj⟩:=simple E n hn (fun _ h => Nat.find_min ex h)
    have count : n≤X.card := by simpa using Fintype.card_le_of_injective _ inj
    let Y:= (range n).image (fun i => (f i).val)
    have sub : Y⊆X := by
      intro y hy
      obtain ⟨i,_,rfl⟩:=mem_image.mp hy
      exact (f i).property
    have yc : Y.card≤k+1 := by
      have h:=hn.1
      exact card_image_le.trans (by rw [card_range];omega)
    obtain ⟨col,ok⟩:=proper Y sub yc
    have mem (i) (h : i≤n) : (f i).val∈Y := by
      by_cases hi : i=n
      · rw [hi,endp]
        exact mem_image_of_mem _ (mem_range.mpr (show 0<n by have:=hn.1;omega))
      exact mem_image_of_mem _ (mem_range.mpr (show i<n by omega))
    let c (i) := (col (f i).val).val
    have parity (i) (h : i≤n) : (i+c i)%2=c 0 := by
      induction i with
      | zero => have : c 0<2 := (col (f 0).val).isLt;omega
      | succ i ih =>
        have prev:=ih (by omega)
        have diff : c i≠c (i+1) := fun eq => ok _ (mem i (by omega)) _ (mem (i+1) h)
          (adj i h) (Fin.ext eq)
        have a : c i<2:=(col (f i).val).isLt
        have b : c (i+1)<2:=(col (f (i+1)).val).isLt
        omega
    have same : c n=c 0 := by simp [c,endp]
    have odd:=hn.1
    have := parity n le_rfl
    omega
  obtain ⟨col,ok⟩:=color E (fun i j => sym i.val j.val) (fun n h => no ⟨n,h⟩)
  refine ⟨fun i => if hi : i∈X then col ⟨i,hi⟩ else 0,?_⟩
  intro i hi j hj h
  simp only [dif_pos hi,dif_pos hj]
  exact ok ⟨i,hi⟩ ⟨j,hj⟩ h
end LongReturns.OddCycle

namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
variable {α Q I J : Type}

def Paint (M : DFA α Q) (e : I→Q) (k B : ℕ) :=
  ∀ X : Finset I,X.card≤k → ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,col i=col j → Cheap M B (e i) (e j)

theorem base (M : DFA α Q) (e : I→Q) : Paint M e 2 0 := by
  classical
  intro X h
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le (α:=X) (β:=Fin 2) (by simpa)
  refine ⟨fun i => if hi : i∈X then f ⟨i,hi⟩ else 0,?_⟩
  intro i hi j hj eq
  simp only [dif_pos hi,dif_pos hj] at eq
  have same : i=j := congrArg Subtype.val (f.injective eq)
  rw [same];exact Cheap.refl _ _ _

theorem upgrade [DecidableEq J] (M : DFA α Q) (e : I→Q) (g : J→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M g k B)
    (compress : ∀ Y : Finset I,Y.card≤k+1 →
      ∃ (w : List α) (f : I→J),w.length≤C ∧ (Y.image f).card≤k ∧
        ∀ i∈Y,M.evalFrom (e i) w=g (f i)) :
    Paint M e (k+2) (B+C) := by
  classical
  intro X xc
  let R (i j : I) := ¬Cheap M (B+C) (e i) (e j)
  have sym (i j) (h : R i j) : R j i := fun h' => h h'.symm
  have colors : ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
    apply extend R sym X k ev xc
    intro Y _ yc
    obtain ⟨w,f,wl,small,act⟩:=compress Y yc
    obtain ⟨col,ok⟩:=prev _ small
    refine ⟨col ∘ f,?_⟩
    intro i hi j hj hard eq
    obtain ⟨t,tl,ht⟩:=ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) eq
    exact hard ⟨w++t,by rw [List.length_append];omega,
      by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act i hi,act j hj,ht]⟩
  obtain ⟨col,ok⟩:=colors
  exact ⟨col,fun i hi j hj eq => by by_contra no;exact ok i hi j hj no eq⟩

theorem globalStep [DecidableEq Q] (M : DFA α Q) (k B C : ℕ) (ev : k%2=0)
    (prev : Paint M id k B) (price : PairIn M (k+1) C) :
    Paint M id (k+2) (B+C) := by
  apply upgrade M id id k B C ev prev
  intro Y yc
  obtain ⟨w,wl,ws⟩:=ChromaticFive.drop M _ _ price Y yc
  exact ⟨w,fun i => M.evalFrom i w,wl,ws,fun _ _ => rfl⟩

theorem pull [DecidableEq Q] (M : DFA α Q) (e : I→Q) (k B : ℕ)
    (h : Paint M id k B) : Paint M e k B := by
  intro X xc
  obtain ⟨col,ok⟩:=h (X.image e) (card_image_le.trans xc)
  exact ⟨col ∘ e,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩
variable [Fintype Q] [DecidableEq Q]

theorem pay (M : DFA α Q) (hs : M.IsSynchronizing) {r : ℕ}
    (e : Fin r→Q) (c : Q→Fin r) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B : ℕ) (p : Paint M e r B) : PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  by_cases size : 2≤Fintype.card Q
  · obtain ⟨col,ok⟩:=p univ (by simp)
    have two:=ChromaticFourTail.step M hs (k:=2) (by decide) e u c entry col B
      (fun i j => ok i (mem_univ i) j (mem_univ j))
    convert two using 1
    omega
  intro f fi
  have h:=Fintype.card_le_of_injective _ fi
  rw [Fintype.card_fin] at h
  omega

omit [Fintype Q] in
theorem fourPaint (M : DFA α Q) (B : ℕ) (t : PairIn M 3 B) :
    Paint M id 4 B := by
  simpa only [Nat.zero_add] using globalStep M 2 0 B (by decide) (base M id) t

omit [Fintype Q] in
theorem sixPaint (M : DFA α Q) (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    Paint M id 6 (B+C) :=
  globalStep M 4 B C (by decide) (fourPaint M B t) p

omit [Fintype Q] in
theorem eightPaint (M : DFA α Q) (B C D : ℕ)
    (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    Paint M id 8 (B+C+D) :=
  globalStep M 6 _ D (by decide) (sixPaint M B C t p) s
theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (B C D E : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) (r : PairIn M 9 E) :
    PairIn M 2 (B+C+D+E+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 10 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (globalStep M 8 _ E (by decide) (eightPaint M B C D t p s) r))
end LongReturns.OddCycle

namespace LongReturns.Window54
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def cap (q n : ℕ) := if n<q then (q-1)^2-1 else (n-1)^2

theorem line (q n : ℕ) (lo : 2≤q) (ge : q≤n) :
    (q-1)^2+2*(q-1)*(n-q)≤cap q n := by
  rw [cap,if_neg (not_lt.mpr ge)]
  have e : n-1=q-1+(n-q) := by omega
  rw [e]
  nlinarith
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def bill (n d A W J : ℕ) := 13*d+4*A+6*W+7*n+12+4*J
def freeBill (n d K L : ℕ) := bill n d (2*L) (min (K+4*L) (toll K L)) (n-2)
def closedBill (n d K L : ℕ) := bill n d (K+L) (toll K L) (min (n-2) (4*L))
end LongReturns.Window54

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def adjustment (n r K L A W J : ℕ) :=
  (A=2*L ∧ W=min (K+4*L) (toll K L) ∧ J=n-(r-6)) ∨
  (A=K+L ∧ W=toll K L ∧ J=min (n-(r-6)) (4*L))
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
omit [Fintype Q] [DecidableEq Q] in
theorem primeFinal (M : DFA α Q)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (k : ℕ) (small : k<v.length)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) :
    PairIn M 2 (50*(k+1)+5*(v.length+1)+1) := by
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  intro f _
  refine ⟨0,1,by decide,?_⟩
  obtain ⟨w,wl,eq⟩:=PrimeGate.pairOdd (I:=Fin 11) (by norm_num) (by decide) M e
    (action M e c k) fee (k+1) (v.length+1) (by omega)
    (fun g => Nat.add_le_add_right g.property 1) (fun g => perm g.val g.property)
    all (realize M a e c entry k) _ (by simp) _ gate bad (c (f 0)) (c (f 1))
  rw [Fintype.card_fin,show Nat.choose 11 2=55 by decide,show 55/11=5 by decide] at wl
  refine ⟨a::w,by simp only [List.length_cons];omega,?_⟩
  change M.evalFrom (M.step (f 0) a) w=M.evalFrom (M.step (f 1) a) w
  rwa [entry,entry]
end LongReturns.OrbitWindow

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
end LongReturns.SplitEleven

namespace LongReturns.CrossTen
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth SplitWindow ChromaticFive
variable {α Q : Type}
abbrev J := Fin 10
variable [Fintype Q]

end LongReturns.CrossTen

namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q I : Type} [Fintype Q] [DecidableEq Q]

def oddFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (2*i+3)
def allFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (i+3)
end LongReturns.OddCycle

namespace LongReturns.Boundary95
open Finset OrbitWindow SaturatedRows Window54
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Pending95 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) → Fintype.card Q=95 →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α, v.length=29 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8836

def budget (i : ℕ) := if 95 < i then cap 96 i else if i=95 then 8836 else 8835
end LongReturns.Boundary95

namespace LongReturns.PrimeCycle

def Adj (i j : Fin 11) : Prop :=
  (i.val+1)%11=j.val ∨ (j.val+1)%11=i.val
end LongReturns.PrimeCycle

namespace LongReturns.TightOdd
open Finset OddCycle
variable {I : Type} {r : ℕ}

def Adj (i j : Fin r) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=0 ∧ j.val+1=r) ∨ (j.val=0 ∧ i.val+1=r)

theorem noShort (R : I→I→Prop)
    (small : ∀ X : Finset I,X.card<r →
      ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j)
    (m : ℕ) (lt : m<r) : ¬ClosedOdd R m := by
  classical
  rintro ⟨odd,x,f,ha,hb,h⟩
  let Y := (range m).image f
  have yc : Y.card<r := lt_of_le_of_lt card_image_le (by rwa [card_range])
  obtain ⟨col,ok⟩:=small Y yc
  have mem (i) (p : i≤ m) : f i∈Y := by
    by_cases hi : i=m
    · rw [hi,hb,←ha]
      exact mem_image_of_mem _ (mem_range.mpr (show 0< m by omega))
    exact mem_image_of_mem _ (mem_range.mpr (show i< m by omega))
  let c (i) := (col (f i)).val
  have parity (i) (p : i≤ m) : (i+c i)%2=c 0 := by
    induction i with
    | zero => have : c 0<2 := (col (f 0)).isLt; omega
    | succ i ih =>
      have prev:=ih (by omega)
      have diff : c i≠c (i+1) := fun eq => ok _ (mem i (by omega)) _ (mem (i+1) p)
        (h i p) (Fin.ext eq)
      have a : c i<2:=(col (f i)).isLt
      have b : c (i+1)<2:=(col (f (i+1))).isLt
      omega
  have same : c m=c 0 := by simp [c,ha,hb]
  have := parity m le_rfl
  omega

theorem rigid (R S : Fin r→Fin r→Prop)
    (sym : ∀ i j,R i j → R j i) (symS : ∀ i j,S i j → S j i)
    (sub : ∀ i j,S i j → R i j)
    (small : ∀ X : Finset (Fin r),X.card<r →
      ∃ col : Fin r→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j)
    (fail : ¬∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j) :
    ∃ f : Fin r ≃ Fin r,(∀ i j,Adj i j → S (f i) (f j)) ∧
      ∀ i j,R (f i) (f j) → Adj i j := by
  classical
  have ex : ∃ n,ClosedOdd S n := by
    by_contra none
    exact fail (color S symS (fun n h => none ⟨n,h⟩))
  have same : Nat.find ex=r := by
    obtain ⟨_,_,_,inj⟩:=simple S (Nat.find ex) (Nat.find_spec ex) (fun _ h => Nat.find_min ex h)
    have upper : Nat.find ex ≤ r := by simpa using Fintype.card_le_of_injective _ inj
    apply le_antisymm upper
    by_contra! lt
    apply noShort S (r:=r) _ _ lt (Nat.find_spec ex)
    intro X hX
    obtain ⟨col,ok⟩:=small X hX
    exact ⟨col,fun i hi j hj e => ok i hi j hj (sub _ _ e)⟩
  have odd : ClosedOdd S r:= by have p:=Nat.find_spec ex; rw [same] at p; exact p
  obtain ⟨v,close,edge,inj⟩:=simple S r odd (fun m h => Nat.find_min ex (by omega))
  let f : Fin r ≃ Fin r := Equiv.ofBijective (fun i => v i.val)
    ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨f,?_,?_⟩
  · intro i j h
    change S (v i.val) (v j.val)
    rcases h with h|h|⟨a,b⟩|⟨a,b⟩
    · rw [←h];exact edge _ i.isLt
    · rw [←h];exact symS _ _ (edge _ j.isLt)
    · have p:=edge _ j.isLt;rw [b,close] at p;rw [a];exact symS _ _ p
    · have p:=edge _ i.isLt;rw [b,close] at p;rw [a];exact p
  have walk (i j : ℕ) (ij : i≤j) (jr : j≤r) : Walk R (j-i) (v i) (v j) := by
    refine ⟨fun x => v (i+x),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro x hx
    exact sub _ _ (edge _ (by omega))
  have ordered (i j : Fin r) (ij : i.val≤j.val) (h : R (f i) (f j)) : Adj i j := by
    change R (v i.val) (v j.val) at h
    by_contra contra
    unfold Adj at contra
    have rodd:=odd.1
    by_cases even : (j.val-i.val)%2=0
    · exact noShort R small (j.val-i.val+1) (by omega)
        ⟨by omega,_,(walk _ _ ij j.isLt.le).cat (.one (sym _ _ h))⟩
    have back:=walk j.val r j.isLt.le le_rfl
    rw [close] at back
    exact noShort R small (i.val-0+1+(r-j.val)) (by omega)
      ⟨by omega,_,((walk 0 _ (Nat.zero_le _) i.isLt.le).cat (.one h)).cat back⟩
  intro i j h
  rcases le_total i.val j.val with w|w
  · exact ordered i j w h
  have p:=ordered j i w (sym _ _ h)
  unfold Adj at *
  omega

end LongReturns.TightOdd

namespace LongReturns.TightOdd
open Finset ChromaticFive OddCycle
variable {α Q γ : Type} {r : ℕ}

def Preserves (g : γ → Fin r → Fin r) (f : Fin r ≃ Fin r) : Prop :=
  ∀ a i j, Adj i j → Adj (f.symm (g a (f i))) (f.symm (g a (f j)))
variable [Fintype Q] [DecidableEq Q]
end LongReturns.TightOdd

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

theorem tightOrbit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U : Finset I) (proper : U≠univ) (inv : Invar M e c k U)
    (cap : (pool c U).card < U.card+k+l) :
    ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  classical
  intro i hi j hj
  let D := action M e c l
  let X := univ.filter (fun x => ∃ w : List (Letter α l),D.evalFrom i w=x)
  have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : X⊆U := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (inv g.val (g.property.trans lk) _).mpr ih
  have short : Invar M e c l X := by
    apply OrbitWindow.reflect M e c l l le_rfl (fun _ h => perm _ (h.trans lk))
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have eq : X=U := by
    by_contra ne
    exact no_split M reach e c ei onto l k lk U X ⟨i,xi⟩
      (ssubset_of_subset_of_ne sub ne) proper inv short cap
  exact (mem_filter.mp (show j∈X by rw [eq];exact hj)).2

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Blocked (M : DFA α Q) (e : I→Q) (R : ℕ) (i j : I) := ¬Cheap M R (e i) (e j)

omit [Fintype Q] [DecidableEq Q] in
theorem Blocked.rev {M : DFA α Q} {e : I→Q} {R : ℕ} {i j : I}
    (h : Blocked M e R i j) : Blocked M e R j i := fun q => h q.symm
omit [DecidableEq Q] in
theorem finishCut (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (T : ℕ)
    (X : Finset I) (x : Clique M e T X)
    (y : ∀ i∉X,∀ j∉X, Cheap M T (e i) (e j)) :
    PairIn M 2 (T+Fintype.card Q) := by
  apply pairSign M hs reach a e c onto entry T univ univ_nonempty X (subset_univ _) x
  · exact fun i hi j hj => y i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2
  · intro i hi j hj
    exact (mem_compl.mp hj (mem_univ _)).elim
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Cell (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ) (U : Finset (Fin 11)) :=
  U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧ ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem cellStep {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (g : Letter α l) :
    (action M e c l).step x g∈V :=
  (cv.2.2.1 g.val g.property x).mpr hx

omit [Fintype Q] [DecidableEq Q] in
theorem cellWord {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (w : List (Letter α l)) :
    (action M e c l).evalFrom x w∈V := by
  induction w using List.reverseRecOn with
  | nil => exact hx
  | append_singleton w g ih =>
    rw [DFA.evalFrom_of_append]
    exact cellStep cv _ ih g

omit [Fintype Q] [DecidableEq Q] in
theorem pushHard {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l N R T : ℕ}
    (cost : R+N*(l+1)≤T) {w : List (Letter α l)} (len : w.length≤N)
    {i j : I} (h : Blocked M e T i j) :
    Blocked M e R ((action M e c l).evalFrom i w) ((action M e c l).evalFrom j w) :=
  fun cheap => h (inc (pullEdge M a e c entry l w R i j cheap)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (l+1) len) R).trans cost))
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private def Part55 (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ) (U : Finset (Fin 11)) : Prop :=
  U.Nonempty ∧ U≠univ ∧ Invar M e c k U

private def Four (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ) : Prop :=
  ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ A.card+B.card+C.card+D.card=11 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def WithinThree (M : DFA α Q) (e : I→Q) (R : ℕ) (x i : I) :=
  (∃ y, Blocked M e R i y ∧ Blocked M e R y x) ∨
  (∃ y z, Blocked M e R i y ∧ Blocked M e R y z ∧ Blocked M e R z x)
end LongReturns.Window55

namespace LongReturns.Window55
open Finset
variable {α Q : Type}

private def Good (a b : ℕ) := Nat.Coprime a b ∧ a*b≤12
private def Found (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (R : Fin 11 → Fin 11 → Prop) : Prop :=
  ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ Nat.Coprime A.card B.card ∧
      A.card*B.card≤12 ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D
end LongReturns.Window55

namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

def Bicolour (R : I→I→Prop) (U : Finset I) :=
  ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,R i j → col i≠col j

open scoped Classical in
noncomputable def hood (R : I→I→Prop) (U : Finset I) (i : I) := U.filter (R i)
end LongReturns.TightOdd

namespace LongReturns.AffinePrices
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
theorem payRank (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (r B : ℕ) (ge : r≤Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤r) (paint : Paint M id r B) :
    PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  exact pay M hs e c u entry _ (pull M e _ _ paint)
end LongReturns.AffinePrices

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitWindow
variable {α Q I : Type} [DecidableEq I]

theorem independentTriple (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (free : ∀ i j k,R i j → R i k → ¬R j k)
    (U : Finset I) (uc : U.card=6) :
    ∃ S : Finset I,S⊆U ∧ S.card=3 ∧ ∀ i∈S,∀ j∈S,¬R i j := by
  classical
  have irrefl (i) : ¬R i i := fun h => free _ _ _ h h h
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
  let N:=U.filter (R x)
  have sub : N⊆U := filter_subset _ _
  by_cases big : 3≤N.card
  · obtain ⟨S,ss,size⟩:=exists_subset_card_eq big
    exact ⟨S,ss.trans sub,size,fun i hi j hj =>
      free x i j (mem_filter.mp (ss hi)).2 (mem_filter.mp (ss hj)).2⟩
  let T:=(U\N).erase x
  have mem : x∈U\N:=mem_sdiff.mpr ⟨hx,fun h => irrefl x (mem_filter.mp h).2⟩
  have high : 3≤T.card:=by rw [show T=(U\N).erase x from rfl,card_erase_of_mem mem,
    card_sdiff_of_subset sub];omega
  have miss : ∃ i∈T,∃ j∈T,i≠j ∧ ¬R i j := by
    by_contra! full
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<T.card by omega)
    have tc : 2≤(T.erase i).card:=by rw [card_erase_of_mem hi];omega
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<(T.erase i).card by omega)
    obtain ⟨k,hk⟩:=card_pos.mp (show 0<((T.erase i).erase j).card by
      rw [card_erase_of_mem hj];omega)
    obtain ⟨ji,jt⟩:=mem_erase.mp hj
    obtain ⟨kj,kl⟩:=mem_erase.mp hk
    obtain ⟨ki,kt⟩:=mem_erase.mp kl
    exact free _ _ _ (full i hi j jt ji.symm) (full i hi k kt ki.symm) (full j jt k kt kj.symm)
  obtain ⟨i,hi,j,hj,ne,off⟩:=miss
  have pick (a) (ha : a∈T) : a≠x ∧ a∈U ∧ ¬R x a := by
    obtain ⟨ne',h⟩ := mem_erase.mp ha
    obtain ⟨ha',hn⟩:= mem_sdiff.mp h
    exact ⟨ne',ha',fun r => hn (mem_filter.mpr ⟨ha',r⟩)⟩
  obtain ⟨ix,iu,xi⟩:=pick i hi
  obtain ⟨jx,ju,xj⟩:=pick j hj
  refine ⟨{x,i,j},by simp [insert_subset_iff,hx,iu,ju],?_,?_⟩
  · rw [card_insert_of_notMem (by simp [ix.symm,jx.symm]),card_pair ne]
  · intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      solve | exact irrefl _ | assumption | exact fun h => off (sym _ _ h) |
        exact fun h => xi (sym _ _ h) | exact fun h => xj (sym _ _ h)

theorem paintFive (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (free : ∀ i j k,R i j → R i k → ¬R j k)
    (Y S : Finset I) (yc : Y.card=5) (sub : S⊆Y) (sc : S.card=3)
    (ind : ∀ i∈S,∀ j∈S,¬R i j) :
    ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j := by
  classical
  have parts (X : Finset I) (left : ∀ i∈X,∀ j∈X,¬R i j)
      (right : ∀ i∈Y\X,∀ j∈Y\X,¬R i j) :
      ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j := by
    refine ⟨fun i => if i∈X then 0 else 1,?_⟩
    intro i hi j hj r
    by_cases a : i∈X <;> by_cases b : j∈X
    · exact (left _ a _ b r).elim
    · simp [a,b]
    · simp [a,b]
    · exact (right _ (mem_sdiff.mpr ⟨hi,a⟩) _ (mem_sdiff.mpr ⟨hj,b⟩) r).elim
  by_cases ok : ∀ i∈Y\S,∀ j∈Y\S,¬R i j
  · exact parts S ind ok
  push Not at ok
  obtain ⟨x,hx,y,hy,r⟩:=ok
  have ne : x≠y := fun h => by subst y;exact free _ _ _ r r r
  have eq : ({x,y}:Finset I)=Y\S := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hx,hy]) (by rw [card_pair ne,card_sdiff_of_subset sub,yc,sc])
  let X := Y.filter (fun i => ¬R x i)
  have keep (i : I) (hi : i∈X) : i=x ∨ i∈S := by
    obtain ⟨iy,off⟩:=mem_filter.mp hi
    by_cases is : i∈S
    · exact Or.inr is
    have m : i∈Y\S := mem_sdiff.mpr ⟨iy,is⟩
    rw [←eq,mem_insert,mem_singleton] at m
    exact Or.inl (m.resolve_right (by intro h;apply off;rw [h];exact r))
  have out (i : I) (hi : i∈Y\X) : R x i := by
    obtain ⟨iy,no⟩:=mem_sdiff.mp hi
    by_contra bad
    exact no (mem_filter.mpr ⟨iy,bad⟩)
  apply parts X _ (fun i hi j hj => free x i j (out i hi) (out j hj))
  intro i hi j hj adj
  rcases keep i hi with rfl|a
  · exact (mem_filter.mp hj).2 adj
  rcases keep j hj with rfl|b
  · exact (mem_filter.mp hi).2 (sym _ _ adj)
  exact ind _ a _ b adj
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive
open SplitWindow (Closed expand inc)
variable {α Q I : Type} [DecidableEq I] [Fintype I] [DecidableEq Q]

theorem orbitSix (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U : Finset I) (uc : U.card=6) (st : Closed (action M e c k) U)
    (whole : ∀ S : Finset I,S.Nonempty → S⊂U → ¬Closed (action M e c k) S)
    (B : ℕ) (p3 : PairIn M 3 B) :
    ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,col i=col j → Cheap M (B+3*(k+1)) (e i) (e j) := by
  classical
  let R (i j : I) := ¬Cheap M B (e i) (e j)
  have sym (i j : I) (h : R i j) : R j i := fun e' => h e'.symm
  have four:=OddCycle.pull M e _ _ (OddCycle.fourPaint M B p3)
  have free (i j h : I) (p : R i j) (q : R i h) (r : R j h) : False := by
    have sz : ({i,j,h}:Finset I).card≤4 := by
      have g:=card_insert_le i ({j,h}:Finset I)
      have g':=card_insert_le j ({h}:Finset I)
      rw [card_singleton] at g'
      omega
    obtain ⟨f,good⟩ := four _ sz
    have ij : f i≠f j := fun eq => p (good _ (by simp) _ (by simp) eq)
    have ih : f i≠f h := fun eq => q (good _ (by simp) _ (by simp) eq)
    have jh : f j≠f h := fun eq => r (good _ (by simp) _ (by simp) eq)
    omega
  obtain ⟨S,sub,sc,ind⟩:=independentTriple R sym free U uc
  let D:=action M e c k
  let T (i j : I) := ¬Cheap M (B+3*(k+1)) (e i) (e j)
  suffices ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,T i j → col i≠col j by
    obtain ⟨col,ok⟩:=this
    exact ⟨col,fun i hi j hj eq => by by_contra fail;exact ok i hi j hj fail eq⟩
  apply OddCycle.extend T (fun _ _ h h' => h h'.symm) U 4 (by decide) (by omega)
  intro Y small yc
  by_cases tiny : Y.card≤4
  · obtain ⟨f,ok⟩:=four _ tiny
    exact ⟨f,fun i hi j hj h eq => h (inc (ok i hi j hj eq) (by omega))⟩
  have one : (U\Y).card=1:=by rw [card_sdiff_of_subset small];omega
  obtain ⟨x,eq⟩:=card_eq_one.mp one
  have xu : x∈U:=(mem_sdiff.mp (show x∈U\Y from eq ▸ mem_singleton_self _)).1
  have fresh : ∃ w : List (Letter α k),w.length≤3 ∧ D.evalFrom x w∉S := by
    by_contra! bad
    have strict : S⊂U := ssubset_of_subset_of_ne sub (fun h => by rw [h] at sc;omega)
    have b:=expand D U whole {x} S (by simp) strict 3 (by
      intro w wl j hj
      obtain rfl:=mem_singleton.mp hj
      exact bad w wl)
    rw [card_singleton] at b
    omega
  obtain ⟨w,wl,avoid⟩:=fresh
  let f (i : I):=D.evalFrom i w
  obtain ⟨g,ge⟩:=GenericHoles.eval_perm D (fun b => perm b.val b.property) w
  have inj : Function.Injective f:=fun i j h => g.injective ((ge _).symm.trans (h.trans (ge _)))
  have closed : U.image f=U := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ inj])
    apply image_subset_iff.mpr
    intro i hi
    have stay (v : List (Letter α k)) (j : I) (hj : j∈U) : D.evalFrom j v∈U := by
      induction v generalizing j with
      | nil => exact hj
      | cons b v ih => exact ih _ (st _ hj b)
    exact stay w _ hi
  have cover : S⊆Y.image f := by
    intro i hi
    obtain ⟨j,ju,h⟩:=mem_image.mp (show i∈U.image f by rw [closed];exact sub hi)
    refine mem_image.mpr ⟨j,?_,h⟩
    by_contra no
    have jx := mem_singleton.mp (show j∈({x}:Finset I) by rw [←eq];exact mem_sdiff.mpr ⟨ju,no⟩)
    apply avoid
    rw [jx] at h
    change f x∈S
    rw [h]
    exact hi
  obtain ⟨col,ok⟩:=paintFive R sym free _ S (by rw [card_image_of_injective _ inj];omega) cover sc ind
  refine ⟨col ∘ f,?_⟩
  intro i hi j hj h eq'
  apply ok (f i) (mem_image_of_mem _ hi) (f j) (mem_image_of_mem _ hj) _ eq'
  intro cheap
  exact h (inc (pullEdge M a e c entry k w B i j cheap)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _))
end LongReturns.Window55

namespace LongReturns.Window55
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem signedPaint (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (B : ℕ) (U : Finset I) (pos : U.Nonempty)
    (paint : ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,col i=col j → Cheap M B (e i) (e j))
    (across : ∀ i∈U,∀ j∈Uᶜ,Cheap M B (e i) (e j)) :
    PairIn M 2 (B+Fintype.card Q) := by
  obtain ⟨col,ok⟩:=paint
  let X:=U.filter (fun i => col i=0)
  have sub : X⊆U:=filter_subset _ _
  refine pairSign M hs reach a e c onto entry B U pos X sub ?_ ?_ across
  · intro i hi j hj
    exact ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · intro i hi j hj
    obtain ⟨a,b⟩:=mem_sdiff.mp hi
    obtain ⟨c,d⟩:=mem_sdiff.mp hj
    have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
    have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
    exact ok i a j c (by omega)

theorem lastPrices (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) (chain : Two M e c k k)
    (x : List α) (rx : (univ.image (fun q => M.evalFrom q x)).card≤10) (ge : 11≤Fintype.card Q)
    (B C D E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p4 : PairIn M 4 D) (p7 : PairIn M 7 E) (p9 : PairIn M 9 F)
    (cross : D+29*(k+1)≤B+3*(k+1))
    (room : 2*(D+Fintype.card Q)+C+E+F+x.length≤2*B+3*(k+1)+1) :
    ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧ t+s≤2*B+3*(k+1)+Fintype.card Q := by
  obtain ⟨U,pos,neg,small,st⟩:=smallSide M e c k perm miss
  by_cases hit : Cross M e D U
  · have across:=fill M a e c entry k perm chain U pos neg st _ hit
    have ub : U.card*Uᶜ.card-1≤29 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    have cheap (i : I) (hi : i∈U) (j : I) (hj : j∈Uᶜ) :
        Cheap M (B+3*(k+1)) (e i) (e j) :=
      inc (across i hi j hj) ((Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) D).trans cross)
    refine ⟨B,B+3*(k+1)+Fintype.card Q,p3,?_,by omega⟩
    by_cases tiny : U.card≤4
    · obtain ⟨col,ok⟩:=OddCycle.pull M e _ _ (OddCycle.fourPaint M B p3) U tiny
      exact signedPaint M hs reach a e c onto entry _ U pos
        ⟨col,fun i hi j hj eq => inc (ok i hi j hj eq) (by omega)⟩ cheap
    have uc : Uᶜ.card=6 := by rw [card_compl,Fintype.card_fin];omega
    have proper : Uᶜ≠univ := by
      intro eq
      rw [eq,card_univ,Fintype.card_fin] at uc
      contradiction
    have other:=dual M e c k perm U st
    have whole (S : Finset I) (sn : S.Nonempty) (sp : S⊂Uᶜ)
        (closed : SplitWindow.Closed (action M e c k) S) : False :=
      chain S Uᶜ sn sp proper (fun i hi b _ => closed i hi b) other
    have paint := orbitSix M a e c entry k perm Uᶜ uc (fun i hi b => other i hi b b.property) whole B p3
    exact signedPaint M hs reach a e c onto entry _ Uᶜ neg paint
      (fun i hi j hj => (cheap j (by simpa using hj) i hi).symm)
  have better : PairIn M 3 (D+Fintype.card Q) := by
    rcases oneSide M e ei D p4 U hit with left|right
    · exact threeCost M hs reach a e c ei onto entry D p4 U pos left hit
    have no : ¬Cross M e D Uᶜ := by
      rintro ⟨u,hu,v,hv,h⟩
      exact hit ⟨v,by simpa using hv,u,hu,h.symm⟩
    exact threeCost M hs reach a e c ei onto entry D p4 Uᶜ neg right no
  exact ⟨_,_,better,OddCycle.ten M hs (by omega) x rx _ _ _ _ better p5 p7 p9,by omega⟩
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

def Costs7 (a b c d : ℕ) :=
  (Nat.Coprime a b ∧ a*b≤8 ∧ c≤8 ∧ d≤8) ∨
  (a=3 ∧ b=4 ∧ c=2 ∧ d=2) ∨
  (a=5 ∧ b=2 ∧ c=2 ∧ d=2)

private def Pivot (a b c d : ℕ) :=
  (a=1 ∧ b≤8 ∧ c≤8 ∧ d≤8) ∨ (a=2 ∧ b=3 ∧ c=3 ∧ d=3) ∨
  (a=3 ∧ b=2 ∧ c=4 ∧ d=2) ∨ (a=3 ∧ b=4 ∧ c=2 ∧ d=2) ∨
  (a=3 ∧ b=2 ∧ c=2 ∧ d=4) ∨ (a=5 ∧ b=2 ∧ c=2 ∧ d=2)
private def Found7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (R : I → I → Prop) : Prop :=
  ∃ A B C D : Finset I, Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧
      Costs7 A.card B.card C.card D.card ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A C ∧ Disjoint B C
end LongReturns.Window55

namespace LongReturns.TightOdd
open Finset ChromaticFive OddCycle
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
omit [DecidableEq Q] in
theorem evade (M : DFA α Q) (hs : M.IsSynchronizing) (g : ℕ) (lo : 2≤g)
    (key : Q→Fin g) (t : Fin g→Q) :
    ∃ v : List α,v.length≤Fintype.card Q-(g-1) ∧
      ¬Function.Surjective (fun i => key (M.evalFrom (t i) v)) := by
  classical
  by_cases onto : Function.Surjective key
  swap
  · exact ⟨[],Nat.zero_le _,fun h => onto (fun i => by obtain ⟨j,hj⟩:=h i; exact ⟨t j,hj⟩)⟩
  let c := key
  let S : Finset (Fin g) := univ.erase ⟨0,by omega⟩
  have sc : S.card=g-1 := by simp [S]
  have pos : S.Nonempty:=card_pos.mp (by omega)
  have small : S.card<g:=by omega
  let _ : Nonempty S := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  let f (i : S) (q : Q) : ℚ := (if c q=i.val then (g:ℚ) else 0)-1
  have kp : (2:ℚ)≤g := by exact_mod_cast lo
  have nz (i : S) (q : Q) : f i q≠0 := by unfold f;split <;> linarith
  have li : LinearIndependent ℚ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a h i
    obtain ⟨u,out⟩ : ∃ u,u∉S := by
      by_contra! full
      have eq : S=univ := eq_univ_of_forall full
      simp [eq] at small
    obtain ⟨q,hq⟩ := (show Function.Surjective c from onto) u
    have miss (j : S) : u≠j.val := by intro eq;exact out (eq ▸ j.property)
    have total : (∑ j,a j)=0 := by
      have eval := congrFun h q
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hq,miss] using eval
    obtain ⟨z,hz⟩ := (show Function.Surjective c from onto) i.val
    have eval := congrFun h z
    have eq : a i * (g:ℚ)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hz,Subtype.val_inj,mul_sub,
        mul_ite,mul_zero,mul_one,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,total,sub_zero,Pi.zero_apply] using eval
    exact (mul_eq_zero.mp eq).resolve_right (by linarith)
  obtain ⟨w,x,wl,bad⟩ := CommonCore.breakFamily g (by omega) M hs f t nz li
  rw [Fintype.card_coe,sc] at wl
  refine ⟨w,wl,?_⟩
  let D (i : Fin g) := c (M.evalFrom (t i) w)
  intro surj
  have ontoD : Function.Surjective D:=surj
  have inj:= (Finite.injective_iff_surjective.mpr ontoD)
  obtain ⟨i,hi⟩ := ontoD x.val
  have form (j : Fin g) : f x (M.evalFrom (t j) w) = (if j=i then (g:ℚ) else 0)-1 := by
    change (if D j=x.val then (g:ℚ) else 0)-1=_
    simp only [←hi,inj.eq_iff]
  apply bad
  simp [form,Finset.sum_sub_distrib]

set_option maxHeartbeats 1000000 in
theorem paletteStep (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g : ℕ) (large : 3≤g) (odd : g%2=1)
    (B : ℕ) (paint : Paint M id (g-1) B)
    (key : Q→Fin g)
    (covers : ∀ Z : Finset Q, Z⊆univ.image (fun q => M.evalFrom q u) → Z.card≤g →
      ¬Bicolour (fun x y => ¬Cheap M B x y) Z → ∀ j,∃ x∈Z,key x=j) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  classical
  let R (x y : Q):= ¬Cheap M B x y
  let S (x y : Q):= ¬Cheap M (B+u.length+(Fintype.card Q-(g-1))) x y
  intro X xc
  suffices Bicolour S X by
    obtain ⟨col,ok⟩:=this
    exact ⟨col,fun x hx y hy eq => by by_contra h;exact ok x hx y hy h eq⟩
  apply OddCycle.extend S (fun _ _ h p => h p.symm) X (g-1) (by omega) (by omega)
  intro Y _ yc
  by_cases low : Y.card<g
  · obtain ⟨col,ok⟩:=paint Y (by omega)
    exact ⟨col,fun x hx y hy h eq => h (SplitWindow.inc (ok x hx y hy eq) (by omega))⟩
  have eq : Y.card=g:=by omega
  let idx : Fin g ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,avoid⟩:=evade M hs g (by omega) (fun q => key (M.evalFrom q u)) (fun i => (idx i).val)
  let b (x : Q) := M.evalFrom (M.evalFrom x v) u
  let p (i : Fin g):=b (idx i).val
  let Z:=univ.image p
  have zc : Z.card≤g:=card_image_le.trans (by simp)
  have colorZ : Bicolour R Z := by
    by_contra bad
    have sub : Z ⊆ univ.image (fun q => M.evalFrom q u) := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      exact mem_image_of_mem _ (mem_univ (M.evalFrom (idx i).val v))
    apply avoid
    intro j
    obtain ⟨x,hx,eqx⟩:=covers Z sub zc bad j
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact ⟨i,eqx⟩
  obtain ⟨col,ok⟩:=colorZ
  have mem (x : Q) (hx : x∈Y) : b x∈Z :=
    mem_image.mpr ⟨idx.symm ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  refine ⟨col ∘ b,?_⟩
  intro x hx y hy h
  apply ok _ (mem x hx) _ (mem y hy)
  rintro ⟨w,wl,act⟩
  exact h ⟨v++u++w,by simp only [List.length_append];omega,by
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,b] using act⟩

end LongReturns.TightOdd

namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive TightOdd LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Cover (g r : ℕ) : Prop :=
  ∀ {I : Type} [DecidableEq I] (R : I→I→Prop), (∀ x y,R x y → R y x) →
    ∀ U : Finset I, U.card≤r →
    (∀ Z : Finset I, Z.card<g → Bicolour R Z) →
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j

def Boundary : Prop := Cover 7 11 ∧ Cover 9 11

theorem step (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g r : ℕ) (large : 3≤g) (odd : g%2=1)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤r) (graph : Cover g r)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  let R (x y : Q):= ¬Cheap M B x y
  have small (Z : Finset Q) (h : Z.card<g) : Bicolour R Z := by
    obtain ⟨col,ok⟩:=paint Z (by omega)
    exact ⟨col,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  obtain ⟨key,ok⟩:=graph R (fun _ _ h p => h p.symm) _ size small
  exact paletteStep M hs u g large odd B paint key ok
end LongReturns.Palette55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private abbrev Fits14 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤16) ∨ (a=3 ∧ b=5 ∧ c=3)
end LongReturns.Window55

namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def ShortOddCover : Prop :=
  ∀ g r : ℕ,3≤g → g%2=1 → r+3≤2*g → Cover g r
end LongReturns.Palette55

namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} {R : I → I → Prop} {c : I → Fin 2} {n m : ℕ} {x y z : I}

def Road (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y : I) :=
  Walk R n x y ∧ ((c x).val+n)%2=(c y).val

theorem Road.nil (x : I) : Road R c 0 x x :=
  ⟨.nil x,by have := (c x).isLt; omega⟩

theorem Road.one (h : R x y) (ne : c x≠c y) : Road R c 1 x y := by
  have a:=(c x).isLt
  have b:=(c y).isLt
  have d : (c x).val≠(c y).val:=fun e => ne (Fin.ext e)
  exact ⟨.one h,by omega⟩

theorem Road.rev (s : ∀ i j,R i j → R j i) (p : Road R c n x y) : Road R c n y x :=
  ⟨p.1.rev s,by have := p.2; have := (c x).isLt; omega⟩

theorem Road.cat (p : Road R c n x y) (q : Road R c m y z) : Road R c (n+m) x z :=
  ⟨p.1.cat q.1,by have a:=p.2; have b:=q.2; omega⟩

def Arms (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y z : I) :=
  ∃ (b : I) (i j k : ℕ),i+j+k<n ∧ Road R c i x b ∧ Road R c j y b ∧ Road R c k z b

theorem Arms.rot (h : Arms R c n x y z) : Arms R c n y z x := by
  obtain ⟨b,i,j,k,d,p,q,u⟩:=h
  exact ⟨b,j,k,i,by omega,q,u,p⟩

theorem Arms.step (p : Road R c 1 x y) {w : I} (h : Arms R c n y z w) :
    Arms R c (n+1) x z w := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨b,1+i,j,k,by omega,p.cat r,q,u⟩

theorem Arms.double (s : ∀ i j,R i j → R j i) (p : Road R c 1 x y)
    (h : Arms R c n y y z) : Arms R c (n+1) x x z := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨x,0,0,k+(i+1),by omega,.nil x,.nil x,u.cat ((r.rev s).cat (p.rev s))⟩

variable [DecidableEq I]

def TreeBound (R : I → I → Prop) (c : I → Fin 2) (T : Finset I) :=
  ∀ x∈T,∀ y∈T,∀ z∈T,Arms R c T.card x y z

theorem grow (s : ∀ i j,R i j → R j i) {T : Finset I} (h : TreeBound R c T)
    (out : x∉T) (atY : y∈T) (p : Road R c 1 x y) : TreeBound R c (insert x T) := by
  intro a ha b hb d hd
  rw [card_insert_of_notMem out]
  simp only [mem_insert] at ha hb hd
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hd with hd|hd <;> subst_vars
  · exact ⟨_,0,0,0,by omega,.nil _,.nil _,.nil _⟩
  · exact Arms.double s p (h y atY y atY _ hd)
  · exact (Arms.double s p (h y atY y atY _ hb)).rot
  · exact Arms.step p (h y atY _ hb _ hd)
  · exact (Arms.double s p (h y atY y atY _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ hd _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ ha _ hb)).rot
  · obtain ⟨v,i,j,k,l,r,q,u⟩:=h a ha b hb d hd
    exact ⟨v,i,j,k,by omega,r,q,u⟩

theorem piece (s : ∀ i j,R i j → R j i) (X : Finset I) (ne : X.Nonempty)
    (ok : ∀ i∈X,∀ j∈X,R i j → c i≠c j) :
    ∃ T : Finset I,T.Nonempty ∧ T⊆X ∧ TreeBound R c T ∧
      ∀ x∈X,∀ y∈T,R x y → x∈T := by
  classical
  obtain ⟨a,ha⟩:=ne
  let F:=X.powerset.filter fun T => a∈T ∧ TreeBound R c T
  have non : F.Nonempty := by
    refine ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp,?_⟩⟩
    intro x hx y hy z hz
    simp only [mem_singleton] at hx hy hz
    subst x; subst y; subst z
    exact ⟨a,0,0,0,by simp,.nil _,.nil _,.nil _⟩
  obtain ⟨T,ht,maximal⟩:=exists_max_image F card non
  obtain ⟨sub,atA,b⟩:=mem_filter.mp ht
  have st:=mem_powerset.mp sub
  refine ⟨T,⟨a,atA⟩,st,b,?_⟩
  intro x hx y hy e
  by_contra out
  have h : insert x T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx st),
    mem_insert_of_mem atA,grow s b out hy (.one e (ok x hx y (st hy) e))⟩
  have w:=maximal _ h
  rw [card_insert_of_notMem out] at w
  omega

end LongReturns.OddProjection

namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} {R : I → I → Prop} {c : I → Fin 2} {g : ℕ}

structure Ring (R : I → I → Prop) (g : ℕ) (v : ℕ → I) : Prop where
  odd : g%2=1
  close : v g=v 0
  edge : ∀ i,i<g → R (v i) (v (i+1))
  short : ∀ n,n<g → ¬ClosedOdd R n

def Rep (g i a : ℕ) := a=i ∨ a=i+g ∨ a=i+2*g

variable {v : ℕ → I}

theorem Ring.arc (h : Ring R g v) (i j : ℕ) (ij : i≤j) (jr : j≤g) :
    Walk R (j-i) (v i) (v j) := by
  refine ⟨fun t => v (i+t),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
  exact fun t ht => h.edge _ (by omega)

theorem Ring.dist (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {i j n : ℕ} (ij : i≤j) (jr : j<g) (p : Walk R n (v i) (v j)) :
    ((j-i+n)%2=1 → g≤j-i+n) ∧ ((j-i+n)%2=0 → j-i≤n) := by
  constructor
  · intro odd
    by_contra! lt
    exact h.short _ lt ⟨odd,_,(h.arc i j ij jr.le).cat (p.rev s)⟩
  · intro ev
    by_contra! lt
    have back:=h.arc j g jr.le le_rfl
    rw [h.close] at back
    have od:=h.odd
    exact h.short (i-0+n+(g-j)) (by omega)
      ⟨by omega,_,((h.arc 0 i (Nat.zero_le _) (by omega)).cat p).cat back⟩

private theorem lengths {i j n a b : ℕ} (ij : i≤j) (jr : j<g) (odd : g%2=1)
    (l : (j-i+n)%2=1 → g≤j-i+n) (r : (j-i+n)%2=0 → j-i≤n)
    (a0 : Rep g i a) (b0 : Rep g j b) (par : (a+n)%2=b%2) :
    (a+n<b+2*g → a≤b+n) ∧ (b+n<a+2*g → b≤a+n) := by
  rcases a0 with rfl|rfl|rfl <;> rcases b0 with rfl|rfl|rfl <;> omega

theorem Ring.bound (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {i j n a b : ℕ} (ig : i<g) (jg : j<g) (p : Walk R n (v i) (v j))
    (u : Rep g i a) (w : Rep g j b) (par : (a+n)%2=b%2) :
    a+n<b+2*g → a≤b+n := by
  rcases le_total i j with d|d
  · obtain ⟨l,r⟩:=h.dist s d jg p
    exact (lengths d jg h.odd l r u w par).1
  · obtain ⟨l,r⟩:=h.dist s d ig (p.rev s)
    exact (lengths d ig h.odd l r w u (by omega)).2

theorem reps (odd : g%2=1) {i j : ℕ} (hi : i<g) (hj : j<g) (a b : ℕ) :
    ∃ u : ℕ, Rep g j u ∧ i≤u ∧ u ≤ i+2*g ∧ (u+a)%2=(i+g+b)%2 := by
  by_cases eq : (j+g+a)%2=(i+g+b)%2
  · exact ⟨j+g,Or.inr (Or.inl rfl),by omega⟩
  by_cases le : i≤j
  · exact ⟨j,Or.inl rfl,by omega⟩
  exact ⟨j+2*g,Or.inr (Or.inr rfl),by omega⟩

theorem Ring.across (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {x y : I} {i j n a b : ℕ} (ig : i<g) (jg : j<g) (px : R x (v i)) (py : R y (v j))
    (u : Rep g i a) (w : Rep g j b) (par : (a+(c x).val)%2=(b+(c y).val)%2)
    (p : Road R c n x y) (lim : a+(n+2)<b+2*g) : a≤b+(n+2) := by
  have q:=((Walk.one (s _ _ px)).cat p.1).cat (Walk.one py)
  rw [show 1+n+1=n+2 by omega] at q
  have r:=p.2
  exact h.bound s ig jg q u w (by omega) lim

variable [DecidableEq I]
set_option maxHeartbeats 1300000 in
theorem Ring.near (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {T : Finset I} (size : T.card+3≤g) (tree : TreeBound R c T)
    {o x y : I} {i j k a b : ℕ} (ho : o∈T) (hx : x∈T) (hy : y∈T)
    (hi : i<g) (hj : j<g) (hk : k<g)
    (po : R o (v i)) (px : R x (v j)) (py : R y (v k))
    (u : Rep g j a) (w : Rep g k b)
    (au : i≤a) (av : a ≤ i+2*g) (bu : i≤b) (bv : b ≤ i+2*g)
    (pa : (a+(c x).val)%2=(i+g+(c o).val)%2)
    (pb : (b+(c y).val)%2=(i+g+(c o).val)%2) : a<b+g := by
  obtain ⟨t,l,m,n,lim,r,p,q⟩:=tree o ho x hx y hy
  have base : Rep g i (i+g):=Or.inr (Or.inl rfl)
  have A:=h.across s hj hi px po u base pa (p.cat (r.rev s)) (by omega)
  have B:=h.across s hi hk po py base w pb.symm (r.cat (q.rev s)) (by omega)
  have D:=h.across s hj hk px py u w (pa.trans pb.symm) (p.cat (q.rev s)) (by omega)
  omega

end LongReturns.OddProjection

namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {c : I → Fin 2}
  {g : ℕ} {v : ℕ → I}

def residue (g : ℕ) (h : 0<g) (a : ℕ) : Fin g := ⟨a%g,Nat.mod_lt _ h⟩

theorem residue_rep (h : 0<g) (i : Fin g) {a : ℕ} (u : Rep g i.val a) :
    residue g h a=i := by
  apply Fin.ext
  change a%g=i.val
  rcases u with rfl|rfl|rfl
  · exact Nat.mod_eq_of_lt i.isLt
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  · rw [two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem residue_adj (h : 0<g) {a b : ℕ} (e : a+1=b ∨ b+1=a) :
    Adj (residue g h a) (residue g h b) := by
  have one (x : ℕ) : x%g+1=(x+1)%g ∨ ((x+1)%g=0 ∧ x%g+1=g) := by
    rw [←Nat.mod_add_mod]
    have lt:=Nat.mod_lt x h
    by_cases sm : x%g+1<g
    · left; exact (Nat.mod_eq_of_lt sm).symm
    · right; rw [show x%g+1=g by omega,Nat.mod_self]; exact ⟨rfl,rfl⟩
  unfold Adj residue
  simp only
  rcases e with rfl|rfl
  · exact (one _).elim Or.inl (fun q=>Or.inr (Or.inr (Or.inr q)))
  · exact (one _).elim (fun q=>Or.inr (Or.inl q)) (fun q=>Or.inr (Or.inr (Or.inl q)))

set_option maxHeartbeats 1800000 in
theorem Ring.paintPiece (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {T : Finset I} (size : T.card+3≤g) (tree : TreeBound R c T)
    (ok : ∀ x∈T,∀ y∈T,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈T,∀ y∈T,R x y → Adj (f x) (f y)) ∧
      ∀ x∈T,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  have pos : 0<g:=by omega
  by_cases hit : ∃ o∈T,∃ i : Fin g,R o (v i.val)
  swap
  · refine ⟨fun x=>⟨(c x).val,by have := (c x).isLt; omega⟩,?_,?_⟩
    · intro x hx y hy e
      have a:=(c x).isLt
      have b:=(c y).isLt
      have ne : (c x).val≠(c y).val:=fun d => ok x hx y hy e (Fin.ext d)
      unfold Adj; simp only; omega
    · intro x hx j e
      exact (hit ⟨x,hx,j,e⟩).elim
  obtain ⟨o,ho,i,po⟩:=hit
  choose a rep lo hi pc using fun (x : I) (j : Fin g) =>
    reps h.odd i.isLt j.isLt (c x).val (c o).val
  let P (x : I) (m : ℕ) := ∃ y∈T,∃ j : Fin g,R y (v j.val) ∧
    ∃ n : ℕ,Road R c n y x ∧ m=a y j+n+1
  have opt (x : I) : ∃ m : ℕ,x∈T → P x m ∧ ∀ t,P x t → m≤t := by
    by_cases hx : x∈T
    · obtain ⟨z,l,b,d,_,r,p,_⟩:=tree o ho x hx o ho
      have ex : ∃ m,P x m:=⟨_,o,ho,i,po,_,r.cat (p.rev s),rfl⟩
      exact ⟨Nat.find ex,fun _=>⟨Nat.find_spec ex,fun t ht=>Nat.find_min' ex ht⟩⟩
    exact ⟨0,fun q=>(hx q).elim⟩
  choose H good using opt
  have par (x : I) (hx : x∈T) : (H x+(c x).val)%2=(i.val+g+(c o).val+1)%2 := by
    obtain ⟨y,_,j,_,n,p,eq⟩:=(good x hx).1
    have l:=pc y j
    have r:=p.2
    omega
  have upper (x : I) (hx : x∈T) (y : I) (hy : y∈T) (e : R x y) : H y≤H x+1 := by
    obtain ⟨t,ht,j,q,n,p,eq⟩:=(good x hx).1
    exact (good y hy).2 _ ⟨t,ht,j,q,_,p.cat (.one e (ok x hx y hy e)),by omega⟩
  refine ⟨fun x=>residue g pos (H x),?_,?_⟩
  · intro x hx y hy e
    have l:=upper x hx y hy e
    have r:=upper y hy x hx (s _ _ e)
    have b:=par x hx
    have d:=par y hy
    have ne : (c x).val≠(c y).val:=fun q=>ok x hx y hy e (Fin.ext q)
    have u:=(c x).isLt
    have w:=(c y).isLt
    exact residue_adj pos (by omega)
  intro x hx j q
  have ceiling:= (good x hx).2 (a x j+0+1) ⟨x,hx,j,q,0,.nil x,rfl⟩
  obtain ⟨y,hy,k,e,n,p,eq⟩:=(good x hx).1
  have r:=h.near s size tree ho hx hy i.isLt j.isLt k.isLt po q e
    (rep x j) (rep y k) (lo x j) (hi x j) (lo y k) (hi y k) (pc x j) (pc y k)
  have lower : a x j≤a y k+(n+2) := by
    by_cases lg : g≤n+2
    · omega
    exact h.across s j.isLt k.isLt q e (rep x j) (rep y k)
      ((pc x j).trans (pc y k).symm) (p.rev s) (by omega)
  have b:=par x hx
  have d:=pc x j
  have diff : H x+1=a x j ∨ a x j+1=H x:=by omega
  exact (residue_rep pos j (rep x j)) ▸ (show Adj (residue g pos (H x))
    (residue g pos (a x j)) from residue_adj pos diff)

end LongReturns.OddProjection

namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {g : ℕ} {v : ℕ → I}

theorem Ring.outside (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    (X : Finset I) (size : X.card+3≤g) (c : I→Fin 2)
    (ok : ∀ x∈X,∀ y∈X,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈X,∀ y∈X,R x y → Adj (f x) (f y)) ∧
      ∀ x∈X,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _=>⟨0,by omega⟩,by simp,by simp⟩
    obtain ⟨T,tn,sub,tree,closed⟩:=piece s X ne ok
    have sz:=card_le_card sub
    obtain ⟨f,ff,fv⟩:=h.paintPiece s (by omega : T.card+3≤g) tree
      (fun x hx y hy=>ok x (sub hx) y (sub hy))
    have less : X \ T ⊂ X := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨x,hx⟩:=tn
      exact fun l=>(mem_sdiff.mp (l (sub hx))).2 hx
    obtain ⟨b,bb,bv⟩:=ih _ less (by have :=card_lt_card less; omega)
      (fun x hx y hy=>ok x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    refine ⟨fun x => if x∈T then f x else b x,?_,?_⟩
    · intro x hx y hy e
      by_cases a : x∈T
      · have d:=closed y hy x a (s _ _ e)
        simp only [if_pos a,if_pos d]
        exact ff x a y d e
      have d : y∉T:=fun l=>a (closed x hx y l e)
      simp only [if_neg a,if_neg d]
      exact bb x (mem_sdiff.mpr ⟨hx,a⟩) y (mem_sdiff.mpr ⟨hy,d⟩) e
    · intro x hx j e
      by_cases a : x∈T
      · simpa only [if_pos a] using fv x a j e
      · simpa only [if_neg a] using bv x (mem_sdiff.mpr ⟨hx,a⟩) j e

theorem projection (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z)
    (C : Finset I) (sub : C⊆U) (eq : C.card=g) (bad : ¬Bicolour R C) :
    ∃ key : I → Fin g,∀ x∈U,∀ y∈U,R x y → Adj (key x) (key y) := by
  classical
  have pos : 0<g:=by omega
  let a : Fin g ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  let E (i j : Fin g) := R (a i).val (a j).val
  have sym : ∀ i j,E i j → E j i:=fun _ _=>s _ _
  have low (Z : Finset (Fin g)) (z : Z.card<g) : Bicolour E Z := by
    let b (i : Fin g):=(a i).val
    obtain ⟨c,hc⟩:=small (Z.image b) (lt_of_le_of_lt card_image_le z)
    exact ⟨c ∘ b,fun i hi j hj=>hc _ (mem_image_of_mem b hi) _ (mem_image_of_mem b hj)⟩
  have fail : ¬∃ col : Fin g→Fin 2,∀ i j,E i j → col i≠col j := by
    rintro ⟨c,ok⟩
    apply bad
    refine ⟨fun x=> if h : x∈C then c (a.symm ⟨x,h⟩) else 0,?_⟩
    intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy]
    apply ok
    simpa only [E,Equiv.apply_symm_apply] using e
  obtain ⟨f,go,back⟩:=rigid E E sym sym (fun _ _ p=>p) low fail
  let F:=f.trans a
  let w (i : ℕ):=(F (residue g pos i)).val
  have ring : Ring R g w := by
    refine ⟨odd,?_,?_,fun n l=>noShort R small n l⟩
    · have p : residue g pos g=residue g pos 0:=by apply Fin.ext; simp [residue]
      simp only [w,p]
    · intro i _
      exact go _ _ (residue_adj pos (Or.inl rfl : i+1=i+1 ∨ i+1+1=i))
  let X:=U \ C
  have xc : X.card+3≤g:=by
    have ss:=card_le_card sub
    rw [show X=U \ C from rfl,card_sdiff_of_subset sub]; omega
  obtain ⟨c,ok⟩:=small X (by omega)
  obtain ⟨b,bb,bw⟩:=ring.outside s X xc c ok
  have wF (x : C) : w (F.symm x).val=x.val := by
    have q:=residue_rep pos (F.symm x) (Or.inl rfl)
    simp only [w,q,Equiv.apply_symm_apply]
  refine ⟨fun x=>if h : x∈C then F.symm ⟨x,h⟩ else b x,?_⟩
  intro x hx y hy e
  by_cases xx : x∈C <;> by_cases yy : y∈C
  · simp only [dif_pos xx,dif_pos yy]
    apply back
    change R (F (F.symm ⟨x,xx⟩)).val (F (F.symm ⟨y,yy⟩)).val
    simpa only [Equiv.apply_symm_apply] using e
  · simp only [dif_pos xx,dif_neg yy]
    have q:=bw y (mem_sdiff.mpr ⟨hy,yy⟩) (F.symm ⟨x,xx⟩) (by rw [wF]; exact s x y e)
    unfold Adj at q ⊢
    tauto
  · simp only [dif_neg xx,dif_pos yy]
    exact bw x (mem_sdiff.mpr ⟨hx,xx⟩) _ (by rw [wF];exact e)
  · simp only [dif_neg xx,dif_neg yy]
    exact bb x (mem_sdiff.mpr ⟨hx,xx⟩) y (mem_sdiff.mpr ⟨hy,yy⟩) e

theorem rainbow (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z) :
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j := by
  classical
  by_cases fail : ∃ C : Finset I,C⊆U ∧ C.card≤g ∧ ¬Bicolour R C
  swap
  · exact ⟨fun _=>⟨0,by omega⟩,fun Z sub z b=>(fail ⟨Z,sub,z,b⟩).elim⟩
  obtain ⟨C,sub,z,b⟩:=fail
  have eq : C.card=g:=le_antisymm z (by by_contra! lt; exact b (small C lt))
  obtain ⟨key,ok⟩:=projection s ge odd U sz small C sub eq b
  refine ⟨key,?_⟩
  intro Z inc _ bad j
  by_contra! missing
  apply bad
  let col (x : I) : Fin 2:=⟨(if (key x).val<j.val then (key x).val+g else (key x).val)%2,by omega⟩
  refine ⟨col,?_⟩
  intro x hx y hy e same
  have l : (key x).val≠j.val:=fun h=>missing x hx (Fin.ext h)
  have r : (key y).val≠j.val:=fun h=>missing y hy (Fin.ext h)
  have q:=ok x (inc hx) y (inc hy) e
  have d:=congrArg Fin.val same
  simp only [col] at d
  unfold Adj at q
  split_ifs at d <;> omega

end LongReturns.OddProjection

namespace LongReturns.CommonCore
open Finset ChromaticFive

theorem breakCount {α Q : Type*} [Fintype Q] (m : ℕ) (hm : 0 < m) (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → ℚ) (e : Fin m → Q) (nz : ∀ q,f q≠0) :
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
    have pos : x ≠ 0 := fun he => nz (e ⟨0,hm⟩) (congrFun (congrArg Subtype.val he) (e ⟨0,hm⟩))
    let _ : Nontrivial (V 0) := ⟨x,0,pos⟩
    exact Module.finrank_pos
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [hm.ne'] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  have escape : orbit r ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit,hz,hn,nz z] at hzero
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
end LongReturns.CommonCore

namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

def Miss (R : I→I→Prop) (k : ℕ) (U : Finset I) :=
  ∀ i∈U,∀ j∈U,R i j → ∃ Y : Finset I,Y⊆U ∧ Y.card=k ∧ Independent R Y ∧ i∉Y ∧ j∉Y

open scoped Classical in
noncomputable def extN (R : I→I→Prop) (U A : Finset I) :=
  U.filter (fun j => ∃ i∈A,i≠j ∧ R i j)

theorem edges (R : I→I→Prop) (U A : Finset I) (j : I) :
    j∈extN R U A ↔ j∈U ∧ ∃ i∈A,i≠j ∧ R i j := by
  classical
  simp [extN]

set_option maxHeartbeats 1000000 in
theorem strictHall (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U)
    (A : Finset I) (sub : A⊆U) (ind : Independent R A) (pos : A.Nonempty) :
    A.card < (extN R U A).card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨i,hi⟩:=pos
    have iu:=sub hi
    obtain ⟨j,ju,ne,adj⟩ : ∃ j∈U,i≠j ∧ R i j := by
      by_contra! no
      obtain ⟨Z,zu,zc,zi,out,_⟩:=avoid i iu i iu (refl i)
      have mix : Independent R (insert i Z) := by
        intro a ha b hb h
        rcases mem_insert.mp ha with rfl|aZ <;> rcases mem_insert.mp hb with rfl|bZ
        · exact (h rfl).elim
        · exact no b (zu bZ) h
        · exact fun e => no a (zu aZ) h.symm (sym _ _ e)
        · exact zi a aZ b bZ h
      have big:=cap _ (insert_subset iu zu) mix
      rw [card_insert_of_notMem out,zc] at big
      omega
    obtain ⟨Y,yu,yc,yi,out,miss⟩:=avoid i iu j ju adj
    let N := extN R U
    have le : A∩Y⊂A := ssubset_of_subset_of_ne inter_subset_left (by
      intro eq; exact out (mem_inter.mp (show i∈A∩Y from by rw [eq];exact hi)).2)
    have mixed : Independent R (A∪(Y\N A)) := by
      intro x hx y hy h
      rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
      · exact ind x ax y ay h
      · obtain ⟨t,m⟩:=mem_sdiff.mp by'
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,x,ax,h,xy⟩)
      · obtain ⟨t,m⟩:=mem_sdiff.mp bx
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,y,ay,h.symm,sym _ _ xy⟩)
      · exact yi x (mem_sdiff.mp bx).1 y (mem_sdiff.mp by').1 h
    have room:=cap _ (union_subset sub (sdiff_subset.trans yu)) mixed
    have inside : N (A∩Y)⊆N A\Y := by
      intro t ht
      obtain ⟨tu,x,hx,ne',ed⟩:=(edges _ _ _ _).mp ht
      obtain ⟨ax,yx⟩:=mem_inter.mp hx
      exact mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨tu,x,ax,ne',ed⟩,fun h => yi _ yx _ h ne' ed⟩
    have low : (A∩Y).card < (N A\Y).card := by
      by_cases e : (A∩Y).Nonempty
      · exact lt_of_lt_of_le (ih _ le (le.le.trans sub)
          (fun x hx y hy => ind x (le.le hx) y (le.le hy)) e) (card_le_card inside)
      rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      exact card_pos.mpr ⟨j,mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨ju,i,hi,ne,adj⟩,miss⟩⟩
    have left:=card_union_add_card_inter A (Y\N A)
    have right:=card_le_card (show A∩(Y\N A) ⊆ A∩Y from
      fun t h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
    have b1:=card_sdiff_add_card_inter Y (N A)
    have b2:=card_sdiff_add_card_inter (N A) Y
    rw [inter_comm Y] at b1
    change A.card < (N A).card
    omega

theorem matchAway [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I) (x : I) (hx : x∈U)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    ∃ A : Finset I,A⊆U.erase x ∧ A.card=k ∧ Independent R A ∧
      ∃ f : A→I,Function.Injective f ∧ ∀ i,f i∈U.erase x ∧ f i∉A ∧ R i.val (f i) := by
  classical
  obtain ⟨A,sub,ac,ai,miss,_⟩:=avoid x hx x hx (refl x)
  refine ⟨A,fun j hj => mem_erase.mpr ⟨fun e => miss (e ▸ hj),sub hj⟩,ac,ai,?_⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i : A => fun j : I => j∈U.erase x ∧ j∉A ∧ R i.val j)).mp
  intro D
  by_cases small : D=∅
  · simp [small]
  let S:=D.image (fun i : A => i.val)
  have sa : S⊆A := by intro i hi;obtain ⟨j,_,rfl⟩:=mem_image.mp hi;exact j.property
  have eq : S.card=D.card:=card_image_of_injective _ Subtype.val_injective
  have lt:=strictHall R sym refl k U cap avoid S (sa.trans sub)
    (fun i hi j hj => ai i (sa hi) j (sa hj)) ((nonempty_iff_ne_empty.mpr small).image _)
  apply le_trans (b:=(extN R U S |>.erase x).card)
  · by_cases e : x∈extN R U S
    · rw [card_erase_of_mem e];omega
    · rw [erase_eq_of_notMem e];omega
  apply card_le_card
  intro j hj
  obtain ⟨ne,inN⟩:=mem_erase.mp hj
  obtain ⟨ju,i,hi,diff,rel⟩:=(edges _ _ _ _).mp inN
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,z,hz,mem_erase.mpr ⟨ne,ju⟩,fun h => ai _ z.property _ h diff rel,rel⟩

end LongReturns.Seven56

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

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset

variable {I : Type}

open scoped Classical in
noncomputable def nbr (R : I→I→Prop) (X : Finset I) (i : I) : Finset I :=
  X.filter (fun t => R i t)

def Bad (R : I→I→Prop) (X : Finset I) : Prop :=
  X.card=7 ∧ (∀ i∈X,(nbr R X i).card=3) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X, t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I] [Fintype I]

theorem regular (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset I) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    U.card=2*k+1 ∧ ∀ x∈U,(nbr R U x).card=3 := by
  classical
  obtain ⟨i,iu⟩:=pos
  obtain ⟨D,du,dc,di,_,_⟩:=avoid i iu i iu (refl i)
  have large:=strictHall R sym refl k U cap avoid D du di (card_pos.mp (by omega))
  have upper : extN R U D⊆U\D := by
    intro j hj
    obtain ⟨ju,t,td,ne,ed⟩:=(edges _ _ _ _).mp hj
    exact mem_sdiff.mpr ⟨ju,fun jd => di t td j jd ne ed⟩
  have up:=card_le_card upper
  rw [card_sdiff_of_subset du] at up
  have uc : U.card=2*k+1:=by omega
  refine ⟨uc,?_⟩
  intro x hx
  obtain ⟨A,sub,ac,_,f,fi,mate⟩:=matchAway R sym refl k U x hx cap avoid
  have outside : (nbr R U x).erase x=extN R U {x} := by
    ext j
    simp only [nbr,mem_erase,mem_filter,edges,mem_singleton,exists_eq_left]
    rw [ne_comm (a:=x) (b:=j)]
    tauto
  have h:=strictHall R sym refl k U cap avoid {x} (singleton_subset_iff.mpr hx)
    (by simp [Independent]) (singleton_nonempty _)
  have b:=atMostTwo R sym k U x hx uc cap (fun y hy z hz _ => avoid y hy z hz)
    A sub ac f fi mate ((nbr R U x).erase x) (by
      intro y hy
      obtain ⟨ne,m⟩:=mem_erase.mp hy
      obtain ⟨yu,ed⟩:=mem_filter.mp m
      exact ⟨mem_erase.mpr ⟨ne,yu⟩,ed⟩)
  have n : x∈nbr R U x:=by simp [nbr,hx,refl]
  rw [card_singleton,← outside,card_erase_of_mem n] at h
  rw [card_erase_of_mem n] at b
  omega
end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1800000 in
theorem noTwins {I : Type} [DecidableEq I] [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (refl : ∀ i,R i i) (k : ℕ) (lo : 2≤k) (U : Finset I) (uc : U.card=2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) (deg : ∀ x∈U,(nbr R U x).card=3) :
    ∀ i∈U,∀ j∈U,i≠j → ∃ t∈U,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t) := by
  classical
  intro i hi j hj ne
  by_contra! twins
  have eq (t : I) (ht : t∈U) (ti : t≠i) (tj : t≠j) : R i t ↔ R j t := twins t ht ti tj
  have nn (a b : I) : b∈nbr R U a ↔ b∈U ∧ R a b:=by simp [nbr]
  have dc:=deg i hi
  have ec : ({i,j} : Finset I).card=2:=card_pair ne
  by_cases link : R i j
  swap
  · have ind : Independent R {i,j}:=by
      intro a ha b hb d h
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact d rfl
      · exact link h
      · exact link (sym _ _ h)
      · exact d rfl
    have lt:=strictHall R sym refl k U cap avoid {i,j} (by simp [insert_subset_iff,hi,hj]) ind (by simp)
    have sub : extN R U {i,j} ⊆ (nbr R U i).erase i := by
      intro t ht
      obtain ⟨tu,y,hy,d,h⟩:=(edges _ _ _ _).mp ht
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_erase.mpr ⟨d.symm,(nn _ _).mpr ⟨tu,h⟩⟩
      have ti : t≠i:=by
        intro same
        subst t
        exact link (sym _ _ h)
      exact mem_erase.mpr ⟨ti,(nn _ _).mpr ⟨tu,(eq _ tu ti d.symm).mpr h⟩⟩
    have bound:=card_le_card sub
    rw [card_erase_of_mem ((nn i i).mpr ⟨hi,refl i⟩),dc] at bound
    omega
  obtain ⟨z,hz,out⟩:=not_subset.mp (show ¬nbr R U i⊆{i,j} from fun h => by
    have c:=card_le_card h
    omega)
  obtain ⟨zu,iz⟩:=(nn _ _).mp hz
  simp only [mem_insert,mem_singleton,not_or] at out
  have jz:=(eq _ zu out.1 out.2).mp iz
  let T : Finset I:={z,i,j}
  have ts : T⊆U:=by simp [T,insert_subset_iff,zu,hi,hj]
  have tc : T.card=3:=by
    rw [show T=insert z {i,j} from rfl,card_insert_of_notMem (by simpa using out),ec]
  have full (a : I) (ha : a∈T) : nbr R U a=T := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [tc,deg a (ts ha)])
    intro b hb
    refine (nn _ _).mpr ⟨ts hb,?_⟩
    simp only [T,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact refl _
    · exact sym _ _ iz
    · exact sym _ _ jz
    · exact iz
    · exact refl _
    · exact link
    · exact jz
    · exact sym _ _ link
    · exact refl _
  obtain ⟨Y,ys,yc,yi,mi,mj⟩:=avoid i hi j hj link
  let Z:=Y\T
  have ze : k≤Z.card+1:=by
    have sub : Y∩T⊆{z}:=by
      intro b hb
      obtain ⟨hy,ht⟩:=mem_inter.mp hb
      simp only [T,mem_insert,mem_singleton] at ht
      rcases ht with h|rfl|rfl
      · exact mem_singleton.mpr h
      · exact (mi hy).elim
      · exact (mj hy).elim
    have bound:=card_le_card sub
    rw [card_singleton] at bound
    have size:=card_sdiff_add_card_inter Y T
    change k≤(Y\T).card+1
    omega
  have zz : Z⊆Y:=sdiff_subset
  have zs:=zz.trans ys
  have zi : Independent R Z:=fun a ha b hb d => yi _ (zz ha) _ (zz hb) d
  have lt:=strictHall R sym refl k U cap avoid Z zs zi (card_pos.mp (by omega))
  have outside : extN R U Z ⊆ U\(T∪Z):=by
    intro b hb
    obtain ⟨bu,a,ha,d,ab⟩:=(edges _ _ _ _).mp hb
    refine mem_sdiff.mpr ⟨bu,?_⟩
    intro inside
    rcases mem_union.mp inside with bt|bz
    · have h : a∈nbr R U b := (nn _ _).mpr ⟨zs ha,sym _ _ ab⟩
      rw [full b bt] at h
      exact (mem_sdiff.mp ha).2 h
    exact zi a ha b bz d ab
  have bound:=card_le_card outside
  have sep : Disjoint T Z:=disjoint_left.mpr (fun _ t z => (mem_sdiff.mp z).2 t)
  rw [card_sdiff_of_subset (union_subset ts zs),card_union_of_disjoint sep,tc,uc] at bound
  omega

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

def Shape (R : I→I→Prop) (k d : ℕ) (X : Finset I) : Prop :=
  X.card=k ∧ (∀ i∈X,(nbr R X i).card=d) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

theorem sameCount (R : I→I→Prop) (U : Finset I)
    (x y i : I) (hx : x∈U) (hy : y∈U)
    (d : ℕ) (a : (nbr R (U.erase x) i).card=d) (b : (nbr R (U.erase y) i).card=d) :
    R i x ↔ R i y := by
  classical
  have erase (t : I) : nbr R (U.erase t) i=(nbr R U i).erase t := by
    ext v
    simp only [nbr,mem_filter,mem_erase]
    tauto
  have count (t : I) (ht : t∈U) (eq : (nbr R (U.erase t) i).card=d) :
      R i t ↔ (nbr R U i).card=d+1 := by
    rw [erase] at eq
    by_cases yes : R i t
    · have inN : t∈nbr R U i := by simp [nbr,ht,yes]
      have pos := card_pos.mpr (show (nbr R U i).Nonempty from ⟨t,inN⟩)
      rw [card_erase_of_mem inN] at eq
      exact iff_of_true yes (by omega)
    · rw [erase_eq_of_notMem (show t∉nbr R U i by simp [nbr,yes])] at eq
      exact iff_of_false yes (by omega)
  exact (count x hx a).trans (count y hy b).symm

theorem oneDiff (A B : Finset I) (a : I) (sz : A.card=B.card)
    (same : ∀ i,i≠a → (i∈A ↔ i∈B)) : A=B := by
  by_cases h : a∈A
  · exact (eq_of_subset_of_card_le (show B⊆A from fun i hi =>
      if e : i=a then e.symm ▸ h else (same i e).mpr hi) sz.le).symm
  · exact eq_of_subset_of_card_le (show A⊆B from fun i hi =>
      (same i (fun e => h (e ▸ hi))).mp hi) sz.ge

theorem incompatible (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (U : Finset I) (a x y : I) (hx : x∈U.erase a) (hy : y∈U.erase a)
    (ne : x≠y) (left : Shape R k d ((U.erase a).erase x))
    (right : Shape R k d ((U.erase a).erase y))
    (Z : Finset I) (sub : Z⊆U) (bad : Shape R k d Z) (xz : x∈Z) (yz : y∈Z) : False := by
  classical
  have f (i j : I) : R i j ↔ R j i := ⟨sym i j,sym j i⟩
  let N (i : I) := (nbr R Z i).erase i
  have nc (i : I) (hi : i∈Z) : (N i).card=d-1 := by
    unfold N
    rw [card_erase_of_mem (show i∈nbr R Z i by simp [nbr,hi,refl]),bad.2.1 i hi]
  have outside (t : I) (hz : t∈Z) (ha : t≠a) (tx : t≠x) (ty : t≠y) : R x t ↔ R y t := by
    have h : t∈U.erase a:=mem_erase.mpr ⟨ha,sub hz⟩
    exact (f x t).trans ((sameCount R (U.erase a) x y t hx hy d
      (left.2.1 t (mem_erase.mpr ⟨tx,h⟩)) (right.2.1 t (mem_erase.mpr ⟨ty,h⟩))).trans (f t y))
  have equal : nbr R Z x=nbr R Z y ∨ N x=N y := by
    by_cases adj : R x y
    · left
      apply oneDiff _ _ a ((bad.2.1 x xz).trans (bad.2.1 y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [nbr,xz,refl,sym _ _ adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [nbr,yz,refl,adj]
      by_cases tz : t∈Z
      · simp only [nbr,mem_filter,tz,true_and,outside t tz ha tx ty]
      · simp [nbr,tz]
    · right
      apply oneDiff _ _ a ((nc x xz).trans (nc y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [N,nbr,(f y t).not.mpr adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [N,nbr,adj]
      by_cases tz : t∈Z
      · simp only [N,nbr,mem_erase,mem_filter,tz,and_iff_right tx,and_iff_right ty,true_and,outside t tz ha tx ty]
      · simp [N,nbr,tz]
  obtain ⟨t,hz,tx,ty,fail⟩:=bad.2.2 x xz y yz ne
  apply fail
  rcases equal with eq|eq
  · simpa only [nbr,mem_filter,hz,true_and] using (show t∈nbr R Z x ↔ t∈nbr R Z y by rw [eq])
  · simpa only [N,mem_erase,nbr,mem_filter,hz,and_iff_right tx,and_iff_right ty,true_and] using (show t∈N x ↔ t∈N y by rw [eq])

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

theorem eraseTwo (U X : Finset I) (a x : I)
    (sub : X⊆U) (size : U.card=X.card+2) (aU : a∈U) (xU : x∈U)
    (na : a∉X) (nx : x∉X) (ne : a≠x) : (U.erase a).erase x=X := by
  symm
  apply eq_of_subset_of_card_le
  · intro t h
    exact mem_erase.mpr ⟨fun e => nx (e ▸ h),mem_erase.mpr ⟨fun e => na (e ▸ h),sub h⟩⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,xU⟩),card_erase_of_mem aU]
    omega

theorem missingSwap (U : Finset I) (P : Finset I→Prop) (k : ℕ)
    (odd : k%2=1) (uc : U.card=k+2)
    (sz : ∀ X,P X → X.card=k)
    (missing : ∀ a∈U,∃ X : Finset I,X⊆U ∧ P X ∧ a∉X) :
    ∃ a∈U,∃ x∈U.erase a,∃ y∈U.erase a,
      x≠y ∧ P ((U.erase a).erase x) ∧ P ((U.erase a).erase y) := by
  classical
  let F := (U.powersetCard 2).filter (fun E => P (U\E))
  have good (E : Finset I) (h : E∈F) : E⊆U ∧ E.card=2 ∧ P (U\E) := by
    simpa only [F,mem_filter,mem_powersetCard,and_assoc] using h
  have cover : F.biUnion id=U := by
    ext a
    constructor
    · intro h
      obtain ⟨E,hE,ha⟩:=mem_biUnion.mp h
      exact (good E hE).1 ha
    · intro ha
      obtain ⟨X,s,p,out⟩:=missing a ha
      have eq : U\(U\X)=X:=by
        ext i
        simp only [mem_sdiff]
        exact ⟨fun ⟨h,t⟩ => by by_contra n;exact t ⟨h,n⟩,fun h => ⟨s h,fun t => t.2 h⟩⟩
      apply mem_biUnion.mpr
      exact ⟨U\X,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨sdiff_subset,by rw [card_sdiff_of_subset s,uc,sz X p];omega⟩,by rwa [eq]⟩,
        mem_sdiff.mpr ⟨ha,out⟩⟩
  have other (a : I) (E : Finset I) (e : E∈F) (ha : a∈E) :
      ∃ x∈U.erase a,E={a,x} ∧ P ((U.erase a).erase x) := by
    obtain ⟨s,count,prop⟩:=good E e
    have pos : (E.erase a).Nonempty:=card_pos.mp (by rw [card_erase_of_mem ha,count];decide)
    obtain ⟨x,hx⟩:=pos
    obtain ⟨ne,xe⟩:=mem_erase.mp hx
    have eq : E={a,x} := (eq_of_subset_of_card_le
      (show ({a,x}:Finset I)⊆E from insert_subset ha (singleton_subset_iff.mpr xe)) (by rw [count,card_pair ne.symm])).symm
    refine ⟨x,mem_erase.mpr ⟨ne,s xe⟩,eq,?_⟩
    have er : (U.erase a).erase x=U\E := by
      ext i
      simp only [eq,mem_sdiff,mem_insert,mem_singleton,mem_erase]
      tauto
    rwa [er]
  by_contra fail
  have dis : (F : Set (Finset I)).PairwiseDisjoint id := by
    intro E e D h ne
    apply disjoint_left.mpr
    intro a ha da
    obtain ⟨x,hx,xe,px⟩:=other a E e ha
    obtain ⟨y,hy,yd,py⟩:=other a D h da
    exact fail ⟨a,(good _ e).1 ha,x,hx,y,hy,fun eq => ne (by rw [xe,yd,eq]),px,py⟩
  have eq : U.card=F.card*2 := by
    rw [←cover,card_biUnion dis]
    calc
      _ = ∑ _∈F, (2:ℕ) := sum_congr rfl (fun E h => (good E h).2.1)
      _ = _ := by simp
  omega

theorem transversal (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (odd : k%2=1) (U : Finset I) (size : U.card=k+2) :
    ∃ V : Finset I, ∀ X : Finset I,X⊆U → Shape R k d X → (X∩V).card=1 := by
  by_cases miss : ∀ a∈U,∃ X : Finset I,X⊆U ∧ Shape R k d X ∧ a∉X
  swap
  · push Not at miss
    obtain ⟨a,_,yes⟩:=miss
    exact ⟨{a},fun X s h => by rw [inter_singleton_of_mem (yes _ s h),card_singleton]⟩
  obtain ⟨a,au,x,xh,y,yh,ne,left,right⟩:=
    missingSwap U (Shape R k d) k odd size (fun X h => h.1) miss
  have first:=incompatible R sym refl k d U a x y xh yh ne left right
  by_cases closed : Shape R k d ((U.erase x).erase y)
  swap
  · refine ⟨{x,y},?_⟩
    intro X s h
    by_cases hx : x∈X
    · have out:=first X s h hx
      have eq : X∩{x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
    · have present : y∈X := by
        by_contra out
        apply closed
        rw [eraseTwo U X x y s (by rw [h.1,size]) (mem_erase.mp xh).2 (mem_erase.mp yh).2 hx out ne]
        exact h
      have eq : X∩{x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
  obtain ⟨xa,xu⟩:=mem_erase.mp xh
  obtain ⟨ya,yu⟩:=mem_erase.mp yh
  have second:=incompatible R sym refl k d U x a y (mem_erase.mpr ⟨xa.symm,au⟩)
    (mem_erase.mpr ⟨ne.symm,yu⟩) ya.symm (by rwa [erase_right_comm]) closed
  have third:=incompatible R sym refl k d U y a x (mem_erase.mpr ⟨ya.symm,au⟩)
    (mem_erase.mpr ⟨ne,xu⟩) xa.symm (by rwa [erase_right_comm]) (by rwa [erase_right_comm])
  refine ⟨{a,x,y},?_⟩
  intro X s h
  have one:=first X s h
  have two:=second X s h
  have three:=third X s h
  have any : a∈X ∨ x∈X ∨ y∈X := by
    by_contra! out
    have eq:=eraseTwo U X a x s (by rw [h.1,size]) au xu out.1 out.2.1 xa.symm
    exact out.2.2 (eq ▸ mem_erase.mpr ⟨ne.symm,yh⟩)
  rcases any with ha|hx|hy
  · have eq : X∩{a,x,y}={a} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectShape (M : DFA α Q) (hs : M.IsSynchronizing)
    (k d : ℕ) (lo : 3≤k) (odd : k%2=1) (ge : k+2≤Fintype.card Q)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤k+2)
    (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬Shape R k d (univ.image (fun q => M.evalFrom q w)) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨V,ok⟩:=transversal R sym refl k d odd U uc
  let f (z : Q) : ℚ:=(if z∈V then (k:ℚ) else 0)-1
  have nz (z : Q) : f z≠0 := by
    have big : (3:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  let idx : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,fail⟩:=CommonCore.breakCount k (by omega) M hs
    (fun z => f (M.evalFrom z b)) (fun i => (idx i).val) (fun z => nz _)
  let g (i : Fin k) := M.evalFrom (M.evalFrom (idx i).val v) b
  let Z := univ.image g
  have image : (univ.image (fun q => M.evalFrom q (u++v++b)))=Z := by
    ext z
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩:=mem_image.mp h
      let y : Y := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
      refine mem_image.mpr ⟨idx.symm y,mem_univ _,?_⟩
      simp [g,y,DFA.evalFrom_of_append]
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      obtain ⟨q,_,hq⟩:=mem_image.mp (idx i).property
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [g,DFA.evalFrom_of_append,hq]
  have small : Z.card≤k:=card_image_le.trans (by simp)
  refine ⟨u++v++b,by simp only [List.length_append];omega,by rw [image];exact small,?_⟩
  rw [image]
  intro bad
  have inside : Z⊆U := by
    intro z h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact sub (mem_image_of_mem _ (mem_univ _))
  have one:=ok Z inside bad
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  have same : Z.filter (fun z => z∈V)=Z∩V := by ext z;simp
  simp only [f,sum_sub_distrib,←sum_filter,same,sum_const,one,bad.1,nsmul_eq_mul]
  ring
end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem upper (M : DFA α Q) (k B : ℕ) (price : PairIn M (k+1) B)
    (X : Finset Q) (h : Independent (Cheap M B) X) : X.card≤k := by
  by_contra! big
  obtain ⟨Y,sy,yc⟩:=exists_subset_card_eq (show k+1≤X.card by omega)
  let idx : Fin (k+1) ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,yc])).symm
  obtain ⟨i,j,ne,e⟩:=price (fun i => (idx i).val)
    (fun _ _ eq => idx.injective (Subtype.ext eq))
  exact h _ (sy (idx i).property) _ (sy (idx j).property)
    (fun eq => ne (idx.injective (Subtype.ext eq))) e

theorem testEdge (M : DFA α Q) (hs : M.IsSynchronizing)
    (k B : ℕ) (lo : 2≤k) (b : List α)
    (hit : ¬Miss (Cheap M B) k (univ.image (fun q => M.evalFrom q b))) :
    PairIn M k (B+b.length+(Fintype.card Q-1)) := by
  classical
  unfold Miss at hit
  push Not at hit
  obtain ⟨x,_,y,_,xy,meet⟩:=hit
  let H (p : Q) := p=x ∨ p=y
  have same (p q : Q) (hp : H p) (hq : H q) : Cheap M B p q := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact xy
    · exact xy.symm
    · exact Cheap.refl _ _ _
  let f (q : Q) : ℚ := (if H (M.evalFrom q b) then (k:ℚ) else 0)-1
  have nz (q : Q) : f q≠0 := by
    have h : (2:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  intro t _
  obtain ⟨w,wl,bad⟩:=breakCount k (by omega) M hs f t nz
  let g (i : Fin k) := M.evalFrom (M.evalFrom (t i) w) b
  by_contra fail
  have hard (i j : Fin k) (ne : i≠j) : ¬Cheap M B (g i) (g j) := by
    rintro ⟨z,zl,eq⟩
    apply fail
    refine ⟨i,j,ne,w++b++z,by simp only [List.length_append];omega,?_⟩
    simp only [DFA.evalFrom_of_append]
    exact eq
  have inj : Function.Injective g := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  let X:=univ.image g
  have sub : X⊆univ.image (fun q => M.evalFrom q b) := by
    intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ _)
  have xc : X.card=k:=by simp [X,card_image_of_injective _ inj]
  have ind : Independent (Cheap M B) X := by
    intro r hr s hs' h
    obtain ⟨i,_,rfl⟩:=mem_image.mp hr
    obtain ⟨j,_,rfl⟩:=mem_image.mp hs'
    exact hard i j (fun e => h (congrArg g e))
  obtain ⟨i,hi⟩ : ∃ i,H (g i) := by
    by_contra! nothit
    have nx : x∉X:=by
      intro h
      obtain ⟨i,_,eq⟩:=mem_image.mp h
      exact nothit i (.inl eq)
    obtain ⟨j,_,eq⟩:=mem_image.mp (meet X sub xc ind nx)
    exact nothit j (.inr eq)
  have form (j : Fin k) : f (M.evalFrom (t j) w) = (if j=i then (k:ℚ) else 0)-1 := by
    change (if H (g j) then (k:ℚ) else 0)-1=_
    have h : H (g j) ↔ j=i := by
      refine ⟨fun yes => ?_,fun e => e.symm ▸ hi⟩
      by_contra ne
      exact hard j i ne (same _ _ yes hi)
    simp only [h]
  apply bad
  simp [form,Finset.sum_sub_distrib]

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem exceptional (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset Q) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset Q,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) : Shape R (2*k+1) 3 U := by
  obtain ⟨uc,deg⟩:=regular R sym refl k lo U pos small cap avoid
  exact ⟨uc,deg,noTwins R sym refl k lo U uc cap avoid deg⟩

theorem twoWords (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 2≤k) (ge : 2*k+3≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+3)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  obtain ⟨w,wl,small,good⟩:=selectShape M hs (2*k+1) 3 (by omega) (by omega) ge
    u b ru rb R sym refl
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) :=
    fun avoid => good (exceptional R sym refl k lo _ pos small
      (fun X _ => upper M k B price X) avoid)
  exact SplitWindow.relax (testEdge M hs k B lo w hit) (by omega)

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I] [Fintype I]

omit [Fintype I] in
private theorem countWeight (R : I → I → Prop) (x : I) (k c t : ℕ)
    (_lo : 3≤k) (ct : 1≤c) (cm : c<2*k+1)
    (U : Finset I)
    (num : ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X →
      (nbr R X x).card+(if x∈X then t else 0)=c) :
    ∃ f : I→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0 := by
  classical
  let m:=2*k+1
  let f (z : I) : ℚ:=((if R x z then (m:ℚ) else 0)+(if z=x then (t:ℚ)*m else 0))-c
  have big : (c:ℚ) < m := by exact_mod_cast cm
  have pos : 1≤(c:ℚ) := by exact_mod_cast ct
  have pos' : 0≤(t:ℚ)*m := by positivity
  refine ⟨f,?_,?_⟩
  · intro z
    unfold f
    by_cases eq : z=x
    · subst z
      rw [if_pos rfl]
      by_cases r : R x x
      · rw [if_pos r];linarith
      rw [if_neg r]
      by_cases t0 : t=0
      · rw [t0];simp;linarith
      have tp : 1≤(t:ℚ) := by exact_mod_cast (show 1≤t by omega)
      nlinarith
    rw [if_neg eq]
    split <;> linarith
  intro X sub xc miss
  have formula:=num X sub xc miss
  have eq : ((nbr R X x).card:ℚ)+(if x∈X then (t:ℚ) else 0)=c := by
    split <;> split at formula <;> first | contradiction | exact_mod_cast formula
  have sc : X.card=m:=xc
  simp only [f,sum_sub_distrib,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sc]
  change ((nbr R X x).card:ℚ)*m+((X.filter (fun z => z=x)).card:ℚ)*((t:ℚ)*m)-(m:ℚ)*c=0
  rw [←eq]
  by_cases hit : x∈X
  · rw [if_pos hit,show (X.filter (fun z => z=x))={x} by ext z;simp;grind,card_singleton]
    push_cast
    ring
  rw [if_neg hit,show (X.filter (fun z => z=x))=∅ by ext z;simp;grind,card_empty]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
theorem weighted56 (k : ℕ) (lo : 3≤k)
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (cap : ∀ Y : Finset I, Independent R Y → Y.card≤k) (U : Finset I) (uc : U.card=2*k+4)
    (outer : ∀ X : Finset I, X.card=2*k+1 → Miss R k X → ∀ x : I,x∉X → 3≤(nbr R X x).card)
    (sparse : ∀ X : Finset I, X⊆U → 7≤X.card → U.card=X.card+3 →
      (∀ i∈X,(nbr R X i).card=3) →
      (∀ i∈U,5≤(nbr R U i).card ∧ (nbr R U i).card≤6) →
      ∀ i∈U\X,(nbr R X i).card+1=(nbr R U i).card) :
    ∃ f : I→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0 := by
  classical
  have shape (X : Finset I) (xc : X.card=2*k+1) (miss : Miss R k X) :=
    exceptional R sym refl k (by omega) X (card_pos.mp (by omega)) xc.le (fun Y _ => cap Y) miss
  have deg (X : Finset I) (xc : X.card=2*k+1) (miss : Miss R k X) := (shape X xc miss).2.1
  have bounds (X : Finset I) (sub : X⊆U) (_xc : X.card=2*k+1) (x : I) :
      (nbr R X x).card+(U.card-X.card)≥(nbr R U x).card := by
    have inc : nbr R U x⊆nbr R X x ∪ (U\X) := by
      intro t h
      simp only [nbr,mem_filter,mem_union,mem_sdiff] at h ⊢
      tauto
    rw [←card_sdiff_of_subset sub]
    exact (card_le_card inc).trans (card_union_le _ _)
  by_cases high : ∃ x∈U,6<(nbr R U x).card
  · obtain ⟨x,hx,high⟩:=high
    obtain ⟨V,ok⟩:=transversal R sym refl (2*k+1) 3 (by omega) (U.erase x)
      (by rw [card_erase_of_mem hx];omega)
    let f (z : I) : ℚ:=(if z∈V then ((2*k+1:ℕ):ℚ) else 0)-1
    refine ⟨f,?_,?_⟩
    · intro z
      have big : 1<((2*k+1:ℕ):ℚ) := by exact_mod_cast (show 1<2*k+1 by omega)
      unfold f
      split <;> linarith
    intro X sub xc miss
    have out : x∉X := by
      intro h
      have := bounds X sub xc x
      have := deg X xc miss x h
      omega
    have one:=ok X (subset_erase.mpr ⟨sub,out⟩) (shape X xc miss)
    have same : X.filter (fun z => z∈V)=X∩V := by ext z;simp
    simp only [f,sum_sub_distrib,←sum_filter,same,sum_const,one,xc,nsmul_eq_mul]
    ring
  push Not at high
  by_cases low : ∃ x∈U,(nbr R U x).card≤4
  · obtain ⟨x,hx,low⟩:=low
    refine countWeight R x k 3 0 lo (by decide) (by omega) U ?_
    intro X sub xc miss
    by_cases xin : x∈X
    · rw [deg X xc miss x xin];simp
    have inc : nbr R X x⊆(nbr R U x).erase x := by
      intro t h
      obtain ⟨ht,rt⟩:=mem_filter.mp h
      exact mem_erase.mpr ⟨fun eq => xin (eq ▸ ht),mem_filter.mpr ⟨sub ht,rt⟩⟩
    have h:=card_le_card inc
    rw [card_erase_of_mem (show x∈nbr R U x from mem_filter.mpr ⟨hx,refl x⟩)] at h
    rw [if_neg xin]
    have := outer X xc miss x xin
    omega
  push Not at low
  have small (i : I) (hi : i∈U) : 5≤(nbr R U i).card ∧ (nbr R U i).card≤6 := ⟨low i hi,high i hi⟩
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
  have b:=small x hx
  refine countWeight R x k ((nbr R U x).card-1) ((nbr R U x).card-4) lo (by omega) (by omega) U ?_
  intro X sub xc miss
  by_cases hit : x∈X
  · rw [if_pos hit,deg X xc miss x hit];omega
  rw [if_neg hit]
  have := sparse X sub (by omega) (by omega) (deg X xc miss) small x (mem_sdiff.mpr ⟨hx,hit⟩)
  omega

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset

set_option maxHeartbeats 700000 in
theorem holes {I : Type} [DecidableEq I] (R : I→I→Prop)
    (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) (U X : Finset I)
    (sub : X⊆U) (lo : 7≤X.card) (diff : U.card=X.card+3)
    (deg : ∀ i∈X,(nbr R X i).card=3)
    (small : ∀ i∈U,5≤(nbr R U i).card ∧ (nbr R U i).card≤6) :
    ∀ i∈U\X,(nbr R X i).card+1=(nbr R U i).card := by
  classical
  let Y:=U\X
  have yc : Y.card=3 := by unfold Y;rw [card_sdiff_of_subset sub];omega
  have yu : Y⊆U:=sdiff_subset
  have split (i : I) : (nbr R X i).card+(nbr R Y i).card=(nbr R U i).card := by
    have sep : Disjoint (nbr R X i) (nbr R Y i) := by
      apply disjoint_left.mpr
      intro j jx jy
      exact (mem_sdiff.mp (mem_filter.mp jy).1).2 (mem_filter.mp jx).1
    rw [←card_union_of_disjoint sep]
    apply congrArg Finset.card
    ext j
    simp only [nbr,Y,mem_filter,mem_union,mem_sdiff]
    have : j∈X → j∈U := fun h => sub h
    tauto
  have flip : (∑ i∈X,(nbr R Y i).card)=(∑ j∈Y,(nbr R X j).card) := by
    have count (i : I) (S : Finset I) :
        (nbr R S i).card=∑ j∈S,if R i j then 1 else 0 := by
      unfold nbr
      rw [card_eq_sum_ones,sum_filter]
    simp_rw [count]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [show R i j ↔ R j i from ⟨sym i j,sym j i⟩]
  have low : (∑ _i∈X,(2:ℕ))≤∑ i∈X,(nbr R Y i).card := by
    apply sum_le_sum
    intro i hi
    have := (small i (sub hi)).1
    have := split i
    have := deg i hi
    omega
  rw [sum_const,smul_eq_mul,flip] at low
  have self (i : I) (hi : i∈Y) : i∈nbr R Y i := mem_filter.mpr ⟨hi,refl i⟩
  have two (i j : I) (hi : i∈Y) (hj : j∈Y) (ne : i≠j) (edge : R i j) :
      (nbr R X i).card≤4 := by
    have js : j∈nbr R Y i := mem_filter.mpr ⟨hj,edge⟩
    have b:=card_le_card (show ({i,j}:Finset I)⊆nbr R Y i from
      insert_subset_iff.mpr ⟨self i hi,singleton_subset_iff.mpr js⟩)
    rw [card_pair ne] at b
    have := split i
    have := (small i (yu hi)).2
    omega
  intro i hi
  have one : nbr R Y i = {i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (self i hi))
    intro j hj
    obtain ⟨jy,edge⟩:=mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra neq
    have ne : j≠i := neq
    have ci:=two i j hi jy ne.symm edge
    have cj:=two j i jy hi ne (sym i j edge)
    have upper : (∑ t∈Y,((nbr R X t).card+(if t=i then 1 else 0)+(if t=j then 1 else 0)))
        ≤ ∑ _t∈Y,(5:ℕ) := by
      apply sum_le_sum
      intro t ht
      by_cases ti : t=i
      · subst t
        simp [ne.symm,show (nbr R X i).card+1≤5 by omega]
      by_cases tj : t=j
      · subst t
        simp [ne,show (nbr R X j).card+1≤5 by omega]
      simp only [if_neg ti,if_neg tj,add_zero]
      have := card_pos.mpr ⟨t,self t ht⟩
      have := split t
      have := (small t (yu ht)).2
      omega
    have iy : i∈Y:=hi
    simp only [sum_add_distrib,sum_ite_eq',if_pos iy,if_pos jy,sum_const,smul_eq_mul,yc] at upper
    omega
  have b:=split i
  rwa [one,card_singleton] at b

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1400000 in
theorem outer56 {I : Type} [DecidableEq I] [Fintype I]
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 3≤k) (X : Finset I) (xc : X.card=2*k+1)
    (cap : ∀ Y : Finset I,Independent R Y → Y.card≤k)
    (avoid : Miss R k X) (x : I) (out : x∉X) : 3≤(nbr R X x).card := by
  classical
  have inside (Y : Finset I) (_ : Y⊆X) (h : Independent R Y) := cap Y h
  have meet (Y : Finset I) (s : Y⊆X) (c : Y.card=k) (h : Independent R Y) :
      ∃ p∈Y,R x p := by
    by_contra! no
    have big := cap (insert x Y) (by
      intro i hi j hj d
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (d rfl).elim
      · exact no j b
      · exact fun e => no i a (sym _ _ e)
      · exact h _ a _ b d)
    rw [card_insert_of_notMem (fun m => out (s m)),c] at big
    omega
  have pos : X.Nonempty := card_pos.mp (by omega)
  have deg := (regular R sym refl k (by omega) X pos xc.le inside avoid).2
  obtain ⟨z,hz⟩ := pos
  obtain ⟨Y,ys,yc,yi,_,_⟩ := avoid z hz z hz (refl _)
  obtain ⟨y,hy,xy⟩ := meet Y ys yc yi
  have yx := ys hy
  have nn (i j : I) : j∈nbr R X i ↔ j∈X ∧ R i j := by simp [nbr]
  have count : ((nbr R X y).erase y).card=2 := by
    rw [card_erase_of_mem ((nn _ _).mpr ⟨yx,refl y⟩),deg y yx]
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<((nbr R X y).erase y).card by omega)
  have pair : ({a,b} : Finset I)=(nbr R X y).erase y :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair ab,count])
  obtain ⟨ax,ya⟩ := (nn _ _).mp (mem_erase.mp ha).2
  obtain ⟨bx,yb⟩ := (nn _ _).mp (mem_erase.mp hb).2
  obtain ⟨A,asub,ac,ai,yao,ao⟩ := avoid y yx a ax ya
  obtain ⟨B,bsub,bc,bi,ybo,bo⟩ := avoid y yx b bx yb
  have dis : Disjoint A B := by
    by_contra bad
    have lower := strictHall R sym refl k X inside avoid (A∩B)
      (inter_subset_left.trans asub)
      (fun i hi j hj => ai i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
      (not_disjoint_iff_nonempty_inter.mp bad)
    have sub : extN R X (A∩B) ⊆ (X\(A∪B)).erase y := by
      intro t ht
      obtain ⟨tx,i,hi,d,e⟩ := (edges _ _ _ _).mp ht
      obtain ⟨ia,ib⟩ := mem_inter.mp hi
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨tx,?_⟩⟩
      · intro h
        subst t
        have u : i∈({a,b} : Finset I) := by
          rw [pair]
          exact mem_erase.mpr ⟨d,(nn _ _).mpr ⟨asub ia,sym _ _ e⟩⟩
        rcases mem_insert.mp u with rfl|ib'
        · exact ao ia
        · exact bo (mem_singleton.mp ib' ▸ ib)
      · intro m
        rcases mem_union.mp m with ta|tb
        · exact ai _ ia _ ta d e
        · exact bi _ ib _ tb d e
    have upper := card_le_card sub
    have absent : y∈X\(A∪B) := mem_sdiff.mpr ⟨yx,by simp [yao,ybo]⟩
    rw [card_erase_of_mem absent,card_sdiff_of_subset (union_subset asub bsub)] at upper
    have eq := card_union_add_card_inter A B
    omega
  obtain ⟨u,ua,xu⟩ := meet A asub ac ai
  obtain ⟨v,vb,xv⟩ := meet B bsub bc bi
  have sub : ({y,u,v} : Finset I) ⊆ nbr R X x :=
    insert_subset ((nn _ _).mpr ⟨yx,xy⟩) (insert_subset ((nn _ _).mpr ⟨asub ua,xu⟩)
      (singleton_subset_iff.mpr ((nn _ _).mpr ⟨bsub vb,xv⟩)))
  have ne : u≠v := fun e => disjoint_left.mp dis ua (e.symm ▸ vb)
  have miss : y∉({u,v} : Finset I) := by
    intro h
    rcases mem_insert.mp h with rfl|eq
    · exact yao ua
    · exact ybo ((mem_singleton.mp eq).symm ▸ vb)
  have result := card_le_card sub
  rw [card_insert_of_notMem miss,card_pair ne] at result
  exact result

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectWeighted (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ) (pos : 0<k)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (U : Finset Q) (sub : (univ.image (fun q => M.evalFrom q b))⊆U)
    (P : Finset Q→Prop) (f : Q→ℚ) (nz : ∀ z,f z≠0)
    (ok : ∀ X : Finset Q,X⊆U → X.card=k → P X → ∑ z∈X,f z=0) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬((univ.image (fun q => M.evalFrom q w)).card=k ∧
        P (univ.image (fun q => M.evalFrom q w))) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
  let idx : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,fail⟩:=CommonCore.breakCount k (by omega) M hs
    (fun z => f (M.evalFrom z b)) (fun i => (idx i).val) (fun z => nz _)
  let g (i : Fin k) := M.evalFrom (M.evalFrom (idx i).val v) b
  let Z := univ.image g
  have image : (univ.image (fun q => M.evalFrom q (u++v++b)))=Z := by
    ext z
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩:=mem_image.mp h
      let y : Y := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
      refine mem_image.mpr ⟨idx.symm y,mem_univ _,?_⟩
      simp [g,y,DFA.evalFrom_of_append]
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      obtain ⟨q,_,hq⟩:=mem_image.mp (idx i).property
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [g,DFA.evalFrom_of_append,hq]
  have small : Z.card≤k:=card_image_le.trans (by simp)
  refine ⟨u++v++b,by simp only [List.length_append];omega,by rw [image];exact small,?_⟩
  rw [image]
  intro bad
  have inside : Z⊆U := by
    intro z h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact sub (mem_image_of_mem _ (mem_univ _))
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  exact ok _ inside bad.1 bad.2

theorem twoWide (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B)
    (exist : ∀ (R : Q→Q→Prop), (∀ i j,R i j → R j i) → (∀ i,R i i) →
      (∀ Y : Finset Q, CommonCore.Independent R Y → Y.card≤k) →
      ∀ U : Finset Q, U.card=2*k+4 → ∃ f : Q→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset Q,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  have cap : ∀ Y : Finset Q, Independent R Y → Y.card≤k:=upper M k B price
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨f,nz,ok⟩:=exist R sym refl cap U uc
  obtain ⟨w,wl,small,good⟩:=selectWeighted M hs (2*k+1) (by omega)
    u b ru U sub (Miss R k) f nz ok
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) := by
    intro avoid
    exact good ⟨(regular R sym refl k (by omega) _ pos small (fun X _ => cap X) avoid).1,avoid⟩
  exact SplitWindow.relax (testEdge M hs k B (by omega) w hit) (by omega)

end LongReturns.Seven56

namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem threeExtra (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  refine twoWide M hs k lo ge u b ru rb B price ?_
  intro R sym refl cap U uc
  exact weighted56 k lo R sym refl cap U uc
    (fun X xc miss => outer56 R sym refl k lo X xc cap miss)
    (fun X => holes R sym refl U X)

end LongReturns.Seven56

namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem shortOdd56 : Palette55.ShortOddCover := by
  intro g r ge odd size I dec R sym U uc small
  exact OddProjection.rainbow sym ge odd U (by omega) small

theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
end LongReturns.Prices56

namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenExtraLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+257≤36*b.length+19*u9.length+54*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenExtraLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+428≤74*b.length+73*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenExtraLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem elevenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+405≤41*b.length+33*u10.length+73*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩
end LongReturns.Prices56

namespace LongReturns.Seven56
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55
open SplitWindow (inc)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
private abbrev Fits14 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤16) ∨ (a=3 ∧ b=5 ∧ c=3)
end LongReturns.Seven56

namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+281≤28*b.length+26*u9.length+53*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+515≤80*b.length+79*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

end LongReturns.Prices56

namespace LongReturns.Seven56
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc)
open scoped Classical
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
private abbrev Fits12 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤14) ∨ (a=c ∧ Nat.Coprime a b ∧ a*(b-1)≤12 ∧ b*(a-1)≤12 ∧ a≤11)
end LongReturns.Seven56

namespace LongReturns.OrbitWindow

open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance56Late56Final (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
theorem late56Final (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+352≤80*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,rz⟩,p8⟩ := bounds M hs a 11 (by decide) e c entry onto l k lk good tr two v bad
  have p2 := primeFinal M a e c entry v bad k small good tr
  let X := univ.image (ret M e c v)
  have low : X.card≤11-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,_⟩ := turns M a e c entry (by simp) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (11-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin 11))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := (project _ _ lands).trans low
  have ry : (univ.image (fun q => M.evalFrom q y)).card≤9 := (project _ _ landsY).trans (by omega)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 :=
    (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)
  let d := v.length
  let n := Fintype.card Q
  let K := k+1
  let L := l+1
  let T := min (2*K+3*L) (3*K+L)
  unfold toll at p8 zl
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs x 10 (by decide) (by omega) rx) (by omega)
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) r11 _ p10) (by rw [List.length_singleton];omega)
  have p8' : PairIn M 8 (d+n+T-4) := SplitWindow.relax p8 (by omega)
  obtain ⟨z7,l7,r7⟩ := advance56Late56Final M 8 _ p8' z rz
  have p7 : PairIn M 7 (d+2*n+T-7) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p8') (by rw [List.length_singleton];omega)
  obtain ⟨z6,l6,r6⟩ := advance56Late56Final M 7 _ p7 z7 r7
  have p6 : PairIn M 6 (d+3*n+T-8) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨z5,l5,r5⟩ := advance56Late56Final M 6 _ p6 z6 r6
  have p5 : PairIn M 5 (2*d+4*n+T-7) :=
    SplitWindow.relax (reuse M hs x 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) rx _ p6) (by omega)
  obtain ⟨z4,l4,r4⟩ := advance56Late56Final M 5 _ p5 z5 r5
  let D := 4*d+K+L+T+6*n-5
  have p4 : PairIn M 4 D :=
    SplitWindow.relax (Seven56.twoWords M hs 4 (by decide) (by omega) y [a] ry r11 _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨z3,l3,r3⟩ := advance56Late56Final M 4 _ p4 z4 r4
  let B := 9*d+2*K+2*L+3*T+9*n-5
  have p3 : PairIn M 3 B :=
    SplitWindow.relax (Seven56.threeExtra M hs 3 (by decide) (by omega) z7 x r7 rx _ p4) (by omega)
  have head : z3.length+27≤12*d+2*K+2*L+6*T+16*n := by omega
  have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧ z3.length+t+s+352≤80*n := by
    by_cases paid : z3.length+B+(50*(k+1)+5*(v.length+1)+1)+352≤80*n
    · exact ⟨_,_,p3,p2,paid⟩
    have goodL (u : List α) (h : u.length≤l) := good u (h.trans lk)
    by_cases connected : Trans M e c l
    · exact ⟨_,_,p3,primeFinal M a e c entry v bad l (by omega) goodL connected,by omega⟩
    have ei : Function.Injective e := fun _ _ h => perm [] (by simp;omega) (congrArg c h)
    have chain : Two M e c l l := by
      intro X Y xn xy yp sx sy
      exact two X Y xn xy yp (fun i hi b h => sx i hi ⟨b.val,h⟩ h)
        (fun i hi b h => sy i hi ⟨b.val,h⟩ h)
    obtain ⟨t,s,h3,h2,ts⟩ := Window55.lastPrices M hs reach a e c ei onto entry
      l goodL connected chain x rx lower _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
    exact ⟨t,s,h3,h2,by omega⟩
  obtain ⟨t,s,h3,h2,ts⟩ := prices
  obtain ⟨z2,l2,r2⟩ := advance56Late56Final M 3 _ h3 z3 r3
  obtain ⟨w,wl,hw⟩ := advance56Late56Final M 2 _ h2 z2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.OrbitWindow

namespace LongReturns.Row56
open Finset
variable {α Q I : Type}

theorem fresh (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (U : Finset I) (pos : U.Nonempty) (i : ℕ)
    (out : ∃ q,∀ x∈U,∀ w : List α,w.length< i → M.evalFrom (e x) w≠q) :
    ∃ x∈U,∃ w : List α,w.length≤ i ∧
      ∀ y∈U,∀ v : List α,v.length< i → M.evalFrom (e y) v≠M.evalFrom (e x) w := by
  obtain ⟨x,hx⟩:=pos
  obtain ⟨q,nq⟩:=out
  by_contra! bad
  have all (w : List α) : ∃ y∈U,∃ v : List α,v.length< i ∧ M.evalFrom (e y) v=M.evalFrom (e x) w := by
    induction w using List.reverseRecOn with
    | nil => exact bad x hx [] (by simp)
    | append_singleton w a ih =>
      obtain ⟨y,hy,v,vl,eq⟩:=ih
      obtain ⟨z,hz,u,ul,ue⟩:=bad y hy (v++[a]) (by simp;omega)
      rw [DFA.evalFrom_of_append,eq,←DFA.evalFrom_of_append] at ue
      exact ⟨z,hz,u,ul,ue⟩
  obtain ⟨w,hw⟩:=reach (e x) q
  obtain ⟨y,hy,v,vl,eq⟩:=all w
  exact nq y hy v vl (eq.trans hw)

end LongReturns.Row56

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

end LongReturns.Row56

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

end LongReturns.Row56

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

end LongReturns.Row56

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem omits {x y : I} (xy : x≠y) (f : I→I) (hit : f x=f y)
    (Z : Finset I) (sz : Z.card+1=Fintype.card I) (avoid : Set.InjOn f (Z : Set I)) :
    Z=univ.erase x ∨ Z=univ.erase y := by
  have loss (a : I) (ha : a∉Z) : Z=univ.erase a := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun eq => ha (eq ▸ hi),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  by_cases hx : x∈Z
  · exact .inr (loss y (fun hy => xy (avoid hx hy hit)))
  exact .inl (loss x hx)

theorem fullExcept (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α) (L : ℕ)
    (lo : 3 ≤ Fintype.card I)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∃ X : Finset I, X.card+1=Fintype.card I ∧ Set.InjOn (ret M e c v) (X : Set I) ∧
      ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I) := by
  unfold PairIn at fail
  push Not at fail
  obtain ⟨p,_,bad⟩:=fail
  have inj (u : List α) (ul : u.length≤L+v.length+3) :
      Function.Injective (fun i => M.evalFrom (p i) u) := by
    intro i j eq
    by_contra ne
    exact bad i j ne ⟨u,ul,eq⟩
  let g (i) := c (p i)
  let X := univ.image g
  have gi : Function.Injective g := by
    intro i j h
    apply inj [a] (by simp)
    change M.step (p i) a=M.step (p j) a
    rw [entry,entry];exact congrArg e h
  have card : X.card+1=Fintype.card I:=by
    rw [show X=univ.image g from rfl,card_image_of_injective _ gi,card_univ,Fintype.card_fin]
    omega
  have injX (u : List α) (ul : u.length≤L+v.length+2) :
      Set.InjOn (fun i => M.evalFrom (e i) u) (X : Set I) := by
    intro i hi j hj h
    obtain ⟨s,_,rfl⟩:=mem_image.mp hi
    obtain ⟨t,_,rfl⟩:=mem_image.mp hj
    refine congrArg g (inj (a::u) (by simp;omega) ?_)
    simp only [DFA.evalFrom_cons,entry]
    exact h
  have act (w : List α) (i : I) : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have ri (w : List α) (wl : w.length≤L+v.length+1) :
      Set.InjOn (ret M e c w) (X : Set I) := by
    intro i hi j hj h
    apply injX (w++[a]) (by simp;omega) hi hj
    simp only [act,h]
  refine ⟨X,card,ri v (by omega),?_⟩
  intro w wl
  refine ⟨ri w (by omega),?_⟩
  intro i hi j hj h
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hi
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hj
  refine congrArg (ret M e c w) (injX ((w++[a])++(v++[a])) (by simp;omega) hs ht ?_)
  simp only [DFA.evalFrom_of_append _ _ (w++[a]) (v++[a]),act,h]

end LongReturns.Row56

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows Module
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1200000 in
theorem switchPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k : ℕ) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (st : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I))
    (t : List α) (tk : t.length<k) (swap : ret M e c t x=y)
    (L : ℕ) (kl : k≤L) (money : Fintype.card Q+t.length+1<L+k+Fintype.card I) :
    PairIn M (Fintype.card I-1) (L+v.length+3) := by
  by_contra fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  let S := ({x,y} : Finset I)ᶜ
  have sc : S.card=Fintype.card I-2 := by rw [card_compl,card_pair xy]
  have pos : S.Nonempty:=card_pos.mp (by omega)
  have xo : x∉S:=by simp [S]
  have yo : y∉S:=by simp [S]
  have inv (w : List α) (h : w.length≤k) (i : I) : ret M e c w i∈S ↔ i∈S := by
    simp only [S,mem_compl,st w h i]
  have ti := perm t tk.le
  have rev : ret M e c t y=x := by
    have p:=(st t tk.le y).mpr (by simp)
    rcases mem_insert.mp p with h|h
    · exact h
    exact (xy (ti (swap.trans (mem_singleton.mp h).symm))).elim
  let T:=t++[a]
  have len : T.length=t.length+1:=by simp [T]
  have act (i : I) : M.evalFrom (e i) T=e (ret M e c t i) := by
    rw [show T=t++[a] from rfl,DFA.evalFrom_of_append]
    exact entry _
  have init : k-T.length+1+k+1≤finrank ℚ (W M (block e X) k) := by
    rcases omits xy _ hit X xc inj with hole|hole
    · have eq : X=insert y S := by
        rw [hole];ext i;simp [S];grind
      rw [eq]
      exact doubleGrowth M reach e c x y xy S pos xo yo k perm inv T (by omega) _ ti
        (fun i h => (inv t tk.le i).mpr h) act rev
    · have eq : X=insert x S := by
        rw [hole];ext i;simp [S];grind
      rw [eq]
      exact doubleGrowth M reach e c y x xy.symm S pos yo xo k perm inv T (by omega) _ ti
        (fun i h => (inv t tk.le i).mpr h) act swap
  have endp : k-T.length+1+k+1+(L-k)+S.card≤Fintype.card Q := by
    apply counts M hs e c onto S X pos ⟨x,xo⟩ (by omega) k L _ kl init
    intro w wl
    obtain ⟨wi,hw⟩:=avoid w wl
    refine ⟨wi,?_⟩
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I := by rwa [card_image_iff.mpr wi]
    rcases omits xy _ hit _ sz hw with hole|hole
    · intro i hi
      change i∈X.image (ret M e c w)
      rw [hole]
      exact mem_erase.mpr ⟨fun eq => xo (eq ▸ hi),mem_univ _⟩
    · intro i hi
      change i∈X.image (ret M e c w)
      rw [hole]
      exact mem_erase.mpr ⟨fun eq => yo (eq ▸ hi),mem_univ _⟩
  omega
end LongReturns.Row56

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem trackHole (M : DFA α Q) (e : I→Q) (c : Q→I) (v : List α)
    (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : I) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I)) :
    ret M e c u z∈({x,y} : Finset I) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

private theorem exposeHole (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k h : ℕ) (kh : k≤h) (money : Fintype.card Q<h+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤h →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    ∃ w : List α,w.length≤h ∧ X.image (ret M e c w)=univ.erase y := by
  by_contra! no
  have same (w : List α) (wl : w.length≤h) : X.image (ret M e c w)=univ.erase x := by
    obtain ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I := by rwa [card_image_iff.mpr wi]
    exact (omits xy _ hit _ sz ok).resolve_right (no w wl)
  have fixed (w : List α) (wl : w.length≤k) : ret M e c w x=x := by
    have t:=same w (wl.trans kh)
    have inj:=perm w wl
    rw [hole,image_erase inj,image_univ_of_surjective (Finite.surjective_of_injective inj)] at t
    by_contra ne
    have bad : ret M e c w x∈univ.erase x:=mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [←t] at bad
    exact notMem_erase _ _ bad
  let D:=univ.filter (fun q => c q=x)
  have dm (q : Q) : q∈D ↔ c q=x := by simp [D]
  have prop : D≠univ := by
    obtain ⟨q,eq⟩:=onto y
    intro all
    exact xy (((dm q).mp (all ▸ mem_univ _)).symm.trans eq)
  have co : Dᶜ≠univ := by
    obtain ⟨q,eq⟩:=onto x
    intro all
    exact mem_compl.mp (show q∈Dᶜ from all ▸ mem_univ _) ((dm q).mpr eq)
  have one:=short_ball M reach {e x} D (singleton_nonempty _) prop k (by
    intro q hq w wl
    rw [mem_singleton.mp hq]
    exact (dm _).mpr (fixed w wl))
  have ei : Function.Injective e := fun _ _ h' => perm [] (by simp) (congrArg c h')
  have pos : X.Nonempty := ⟨y,by rw [hole];exact mem_erase.mpr ⟨xy.symm,mem_univ _⟩⟩
  have many:=short_ball M reach (X.image e) Dᶜ (pos.image _) co h (by
    intro q hq w wl
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    have mem:=mem_image_of_mem (ret M e c w) hi
    rw [same w wl] at mem
    exact mem_compl.mpr (fun a => (mem_erase.mp mem).1 ((dm _).mp a)))
  rw [card_singleton] at one
  rw [card_image_of_injective _ ei,card_compl] at many
  have := D.card_le_univ
  omega

set_option maxHeartbeats 1000000 in
private theorem orientedHole (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l L : ℕ) (lk : l<k) (budget : k+l+1≤L)
    (money : Fintype.card Q+l+1<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3))
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    ∀ t : List α,t.length≤l → ret M e c t x=x ∧ ret M e c t y=y := by
  let B : Finset I:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackHole M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackHole M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  intro t tl
  have tk : t.length<k := by omega
  have ti:=perm t tk.le
  have fx : ret M e c t x=x := by
    by_contra ne
    have swap : ret M e c t x=y:=mem_singleton.mp ((mem_insert.mp (first t tk.le)).resolve_left ne)
    have ty : X.image (ret M e c t)=univ.erase y := by
      rw [hole,image_erase ti,image_univ_of_surjective (Finite.surjective_of_injective ti),swap]
    have st : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈B ↔ i∈B := by
      apply OrbitWindow.reflect M e c k k le_rfl perm B
      intro i hi u hu
      change ret M e c u.val i∈B
      rcases mem_insert.mp hi with rfl|h
      · exact first u.val hu
      rw [mem_singleton.mp h]
      exact after t ty u.val u.property (by have := u.property;omega)
    exact fail (switchPair M hs reach a e c onto entry lo v x y xy hit k perm st t tk swap L
      (by omega) (by omega))
  refine ⟨fx,?_⟩
  obtain ⟨w,wl,wy⟩:=exposeHole M reach e c onto v x y xy hit k (L-l-1) (by omega)
    (by omega) perm X xc hole (fun w wl => avoid w (by omega))
  exact mem_singleton.mp ((mem_insert.mp (after w wy t tk.le (by omega))).resolve_left
    (fun eq => xy (ti (fx.trans eq.symm))))

theorem oneHole (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l L : ℕ) (lk : l<k) (budget : k+l+1≤L)
    (money : Fintype.card Q+l+1<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ t : List α,t.length≤l → ret M e c t x=x ∧ ret M e c t y=y := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  rcases omits xy _ hit X xc inj with hole|hole
  · exact orientedHole M hs reach a e c onto entry lo v x y xy hit k l L lk budget money perm fail
      X xc hole avoid
  intro t tl
  exact (orientedHole M hs reach a e c onto entry lo v y x xy.symm hit.symm k l L lk budget money
    perm fail X xc hole avoid t tl).symm

end LongReturns.Row56

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem starPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (x y : I) (ne : x≠y)
    (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (nine : Cell M e c l ({x,y} : Finset I)ᶜ)
    (P : ℕ) (p3 : PairIn M 3 P) (cheap : Cheap M P (e x) (e y)) :
    PairIn M 2 (P+8*(l+1)+Fintype.card Q) := by
  let T:=P+8*(l+1)
  let U:=({x,y} : Finset I)ᶜ
  have pt : P≤T:=Nat.le_add_right _ _
  by_cases hit : ∃ z∈U, Blocked M e T x z
  · obtain ⟨z,hz,ed⟩:=hit
    have fixed (w : List (Letter α l)) : (action M e c l).evalFrom x w=x := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w g ih =>
        rw [DFA.evalFrom_of_append,ih]
        exact fx g.val g.property
    have all (i : I) (hi : i∈U) : Blocked M e P x i := by
      obtain ⟨v,vh⟩:=nine.2.2.2 z hz i hi
      obtain ⟨w,out,wl⟩:=LongReturns.short_exit (action M e c l) z (U.erase i)
        ⟨v,by rw [vh];exact notMem_erase _ _⟩
      rw [card_erase_of_mem hi,show U.card=9 by rw [show U=({x,y} : Finset I)ᶜ from rfl,
        card_compl,Fintype.card_fin,card_pair ne]] at wl
      have win : (action M e c l).evalFrom z w=i := by
        by_contra no
        exact out (mem_erase.mpr ⟨no,cellWord nine z hz w⟩)
      have hard:=pushHard entry (show P+8*(l+1)≤T from le_rfl) wl ed
      rw [win,fixed] at hard
      exact hard
    apply SplitWindow.relax (finishCut M hs reach a e c onto entry P {x,y} _ _)
      (Nat.add_le_add_right pt _)
    · intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact Cheap.refl _ _ _
      · exact cheap
      · exact cheap.symm
      · exact Cheap.refl _ _ _
    intro i hi j hj
    have paint:=OddCycle.pull M e _ _ (OddCycle.fourPaint M P p3)
    have small : ({x,i,j} : Finset I).card≤4 := by
      have h:=card_insert_le x ({i,j} : Finset I)
      have g:=card_insert_le i ({j} : Finset I)
      rw [card_singleton] at g
      omega
    obtain ⟨col,ok⟩:=paint _ small
    have xi : col x≠col i:=fun eq => all i (mem_compl.mpr hi)
      (ok x (by simp) i (by simp) eq)
    have xj : col x≠col j:=fun eq => all j (mem_compl.mpr hj)
      (ok x (by simp) j (by simp) eq)
    exact ok i (by simp) j (by simp) (by omega)
  have single (z : I) : Cheap M T (e x) (e z) := by
    by_cases member : z∈({x,y} : Finset I)
    · simp only [mem_insert,mem_singleton] at member
      rcases member with rfl|rfl
      · exact Cheap.refl _ _ _
      · exact inc cheap pt
    by_contra no
    exact hit ⟨z,mem_compl.mpr member,no⟩
  apply pairSign M hs reach a e c onto entry T {x} (singleton_nonempty x) {x} (by rfl)
  · intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact Cheap.refl _ _ _
  · intro i hi
    exact ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1).elim
  intro i hi j _
  rw [mem_singleton.mp hi]
  exact single j

end LongReturns.Window55

namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem threeCosts (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (C : ℕ) (p10 : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+8*u10.length+6*u9.length+54*Fintype.card Q+13*C := by
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩
theorem withTen56 (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u : List α) (rb : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (C : ℕ) (p : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+14*u.length+54*Fintype.card Q+19*C := by
  obtain ⟨z,zl,rz⟩:=advance M 10 _ p u ru
  obtain ⟨w,hw,wl⟩:=threeCosts M hs ge b u z rb ru rz _ p
  exact ⟨w,hw,by omega⟩

end LongReturns.Prices56

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem pairCells (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+4*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sub : ({x} : Finset (Fin 11))⊂B := by
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    intro h
    have b:=card_le_card h
    rw [bc,card_singleton] at b
    omega
  have price : B.card+k+l≤(pool c B).card := by
    by_contra! t
    exact no_split M reach e c ei onto l k lk B {x} (singleton_nonempty _) sub bp st ss t
  have cap : (pool c S).card < S.card+3*k := by
    have eq : pool c S=(pool c B)ᶜ := by ext q;simp [pool,S]
    rw [eq,card_compl]
    omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]
  have miss : ¬∀ i∈S,∀ j∈S,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j :=
    fun all => no ⟨sn,sp,si,all⟩
  push Not at miss
  obtain ⟨i,hi,j,hj,miss⟩:=miss
  let D:=action M e c k
  let A:=univ.filter (fun t => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have ai : i∈A:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have aj : j∉A:=by
    intro h
    obtain ⟨w,eq⟩:=(mem_filter.mp h).2
    exact miss w eq
  have asub : A⊆S := by
    intro t ht
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    clear ht
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (si g.val g.property _).mpr ih
  have ast : Invar M e c k A := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro t ht g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  let C:=S\A
  have cst : Invar M e c k C:=by
    intro u ul t
    simp only [C,mem_sdiff,si u ul t,ast u ul t]
  have an : A.Nonempty:=⟨i,ai⟩
  have cn : C.Nonempty:=⟨j,mem_sdiff.mpr ⟨hj,aj⟩⟩
  have ap : A≠univ:=fun eq => aj (eq ▸ mem_univ _)
  have cp : C≠univ:=fun eq => (mem_sdiff.mp (show i∈C from eq ▸ mem_univ _)).2 ai
  have lab : A.card+C.card=S.card :=
    (Nat.add_comm _ _).trans (by rw [show C=S\A from rfl,card_sdiff_of_subset asub,Nat.sub_add_cancel (card_le_card asub)])
  have pools : (pool c A).card+(pool c C).card=(pool c S).card := by
    have pc : pool c C=pool c S\pool c A:=by ext q;simp [pool,C]
    have ps : pool c A⊆pool c S := fun q h =>
      mem_filter.mpr ⟨mem_univ _,asub (mem_filter.mp h).2⟩
    rw [Nat.add_comm,pc,card_sdiff_of_subset ps,Nat.sub_add_cancel (card_le_card ps)]
  have pa:=grow M reach e c ei onto A an ap k ast
  have pc:=grow M reach e c ei onto C cn cp k cst
  refine ⟨A,C,⟨an,ap,ast,tightOrbit M reach e c ei onto k k le_rfl perm A ap ast (by omega)⟩,
    ⟨cn,cp,cst,tightOrbit M reach e c ei onto k k le_rfl perm C cp cst (by omega)⟩,
    lab.trans sc,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),?_⟩
  exact union_sdiff_of_subset asub

end LongReturns.Window55

namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq Q] in
theorem ballInside (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    {X : Finset I} (xi : Invar M e c k X) :
    ball M e X k⊆pool c X := by
  intro q h
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp h
  exact mem_filter.mpr ⟨mem_univ _,(xi w wl i).mpr hi⟩

omit [DecidableEq Q] in
theorem ballProper (M : DFA α Q) (e : I→Q) (c : Q→I)
    (onto : Function.Surjective c) (k : ℕ)
    {X : Finset I} (xp : X≠univ) (xi : Invar M e c k X) :
    ball M e X k≠univ := by
  obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
  obtain ⟨q,eq⟩ := onto i
  intro all
  have p:=ballInside M e c k xi (show q∈ball M e X k from all ▸ mem_univ _)
  exact out (eq ▸ (mem_filter.mp p).2)

theorem growBall (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ) (xi : Invar M e c k X) :
    X.card+k≤(ball M e X k).card := by
  have g:=short_ball M reach (X.image e) (ball M e X k) (xn.image _) (ballProper M e c onto k xp xi) k (by
    intro q hq w wl
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
  rwa [card_image_of_injective _ ei] at g

omit [Fintype I] in
theorem ballSum (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    {X Y Z : Finset I} (xi : Invar M e c k X) (yi : Invar M e c k Y)
    (dis : Disjoint X Y) (un : X∪Y=Z) :
    (ball M e X k).card+(ball M e Y k).card=(ball M e Z k).card := by
  have d : Disjoint (ball M e X k) (ball M e Y k) := by
    apply disjoint_left.mpr
    intro q x y
    exact disjoint_left.mp dis (mem_filter.mp (ballInside M e c k xi x)).2
      (mem_filter.mp (ballInside M e c k yi y)).2
  rw [←card_union_of_disjoint d]
  congr 1
  ext q
  rw [mem_union,ball_mem,ball_mem,ball_mem,←un]
  constructor
  · rintro (⟨i,h,w⟩|⟨i,h,w⟩)
    · exact ⟨i,mem_union.mpr (.inl h),w⟩
    exact ⟨i,mem_union.mpr (.inr h),w⟩
  rintro ⟨i,h,w⟩
  rcases mem_union.mp h with x|y
  · exact Or.inl ⟨i,x,w⟩
  exact Or.inr ⟨i,y,w⟩

omit [DecidableEq Q] in
theorem growAgain (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (xi : Invar M e c k X) :
    (ball M e X l).card+(k-l)≤(ball M e X k).card := by
  have bn : (ball M e X l).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  apply short_ball M reach (ball M e X l) _ bn (ballProper M e c onto k xp xi)
  intro q hq u ul
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
  exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w++u,by simp;omega,DFA.evalFrom_of_append _ _ _ _⟩

theorem cutCapacity (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (k H : ℕ) (kh : k≤H) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (closed : ∀ i∈X,∀ w : List α,w.length≤H → ret M e c w i∈X) :
    (ball M e univ k).card+(H-k)≤Fintype.card Q := by
  have xi : Invar M e c k X := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    exact fun i h g _ => closed i h g.val (g.property.trans kh)
  have yi : Invar M e c k Xᶜ := by intro w wl i;simp only [mem_compl,xi w wl i]
  have total:=ballSum M e c k xi yi disjoint_compl_right (union_compl X)
  have rest:=card_le_card (ballInside M e c k yi)
  have eq : pool c Xᶜ=(pool c X)ᶜ := by ext q;simp [pool]
  rw [eq,card_compl] at rest
  have bn : (ball M e X k).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  have pp : pool c X≠univ := by
    obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
    obtain ⟨q,eq⟩ := onto i
    intro all
    exact out (eq ▸ (mem_filter.mp (show q∈pool c X from all ▸ mem_univ _)).2)
  have ext:=short_ball M reach (ball M e X k) (pool c X) bn pp (H-k) (by
    intro q hq u ul
    obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using closed i hi (w++u) (by simp;omega))
  have cap:=(pool c X).card_le_univ
  omega

end LongReturns.SplitWindow

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private def PieceQuotientExit (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (S : Finset (Fin 11)) := S.Nonempty ∧ S≠univ ∧ Invar M e c k S

omit [Fintype Q] [DecidableEq Q] in
private theorem breakPieceQuotientExit (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : PieceQuotientExit M e c k S) (no : ¬Cell M e c k S) :
    ∃ A C : Finset (Fin 11), PieceQuotientExit M e c k A ∧ PieceQuotientExit M e c k C ∧
      A.card+C.card=S.card ∧
      Disjoint A C ∧ A ∪ C=S := by
  classical
  obtain ⟨sn,sp,si⟩:=ps
  have miss : ¬∀ i∈S,∀ j∈S,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j :=
    fun all => no ⟨sn,sp,si,all⟩
  push Not at miss
  obtain ⟨i,hi,j,hj,miss⟩:=miss
  let D:=action M e c k
  let A:=univ.filter (fun t => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have ai : i∈A:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have aj : j∉A:=by
    intro h
    obtain ⟨w,eq⟩:=(mem_filter.mp h).2
    exact miss w eq
  have asub : A⊆S := by
    intro t ht
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    clear ht
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (si g.val g.property _).mpr ih
  have ast : Invar M e c k A := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro t ht g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  let C:=S\A
  have cst : Invar M e c k C:=by
    intro u ul t
    simp only [C,mem_sdiff,si u ul t,ast u ul t]
  have an : A.Nonempty:=⟨i,ai⟩
  have cn : C.Nonempty:=⟨j,mem_sdiff.mpr ⟨hj,aj⟩⟩
  have ap : A≠univ:=fun eq => aj (eq ▸ mem_univ _)
  have cp : C≠univ:=fun eq => (mem_sdiff.mp (show i∈C from eq ▸ mem_univ _)).2 ai
  have lab : A.card+C.card=S.card :=
    (Nat.add_comm _ _).trans (by rw [show C=S\A from rfl,card_sdiff_of_subset asub,Nat.sub_add_cancel (card_le_card asub)])
  exact ⟨A,C,⟨an,ap,ast⟩,⟨cn,cp,cst⟩,lab,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),
    union_sdiff_of_subset asub⟩

private theorem pricePiece (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : PieceQuotientExit M e c k S)
    (bound : (ball M e S k).card<S.card+2*k) :
    Cell M e c k S := by
  by_contra no
  obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakPieceQuotientExit M e c k perm S ps no
  have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
  have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
  have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
  omega

set_option maxHeartbeats 1600000 in
theorem pairOrAll (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k H : ℕ) (lk : l≤k) (kh : k≤H) (size : Fintype.card Q<11+3*k+l+H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    (∀ U : Finset (Fin 11),U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U) := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]

  have sy : Invar M e c l {y} := by
    have eq : ({y} : Finset (Fin 11))=B\{x} := by
      ext i
      simp only [B,mem_insert,mem_singleton,mem_sdiff]
      grind
    rw [eq]
    intro u ul i
    simp only [mem_sdiff,ss u ul i,B,st u (ul.trans lk) i]
  have price : B.card+k+l≤(ball M e B k).card := by
    have op (i : Fin 11) : ({i} : Finset (Fin 11))≠univ:=by
      intro eq
      have h:=congrArg Finset.card eq
      rw [card_singleton,card_univ,Fintype.card_fin] at h
      omega
    have gx:=growBall M reach e c ei onto l {x} (singleton_nonempty _) (op _) ss
    have gy:=growBall M reach e c ei onto l {y} (singleton_nonempty _) (op _) sy
    rw [card_singleton] at gx gy
    have gxy:=ballSum M e c l ss sy (by simp [ne]) (show ({x}:Finset (Fin 11))∪{y}=B by simp [B])
    have bg:=growAgain M reach e c onto l k lk B ⟨x,mem_insert_self _ _⟩ bp st
    omega
  by_cases cap : (ball M e S k).card<S.card+3*k
  · left
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakPieceQuotientExit M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,pricePiece M reach e c ei onto k perm A pa (by omega),
      pricePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  intro U un up
  by_contra! bad
  have bound:=cutCapacity M reach e c onto k H kh perm U un up bad
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega
end LongReturns.Window55

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

private theorem kernel (p f : I→I) (x y : I) (ne : x≠y) (hit : p x=p y)
    (vr : (univ.image p).card=10)
    (pres : ∀ z∈({x,y}:Finset I),∃ z'∈({x,y}:Finset I),
      (univ.erase z).image f=univ.erase z') :
    ∀ i j,p (f i)=p (f j) → p i=p j := by
  have all (z : I) (hz : z∈({x,y}:Finset I)) : (univ.erase z).image p=univ.image p := by
    apply Subset.antisymm (image_mono p (erase_subset _ _))
    intro i hi
    obtain ⟨a,_,rfl⟩:=mem_image.mp hi
    by_cases equal : a=z
    · subst a
      rcases mem_insert.mp hz with h|h
      · rw [h]
        exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,hit.symm⟩
      rw [mem_singleton.mp h]
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,hit⟩
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨equal,mem_univ _⟩,rfl⟩
  have inj (z : I) (hz : z∈({x,y}:Finset I)) :
      Set.InjOn (p ∘ f) (↑(univ.erase z) : Set I) := by
    obtain ⟨z',zh,eq⟩:=pres z hz
    apply card_image_iff.mp
    rw [←image_image,eq,all z' zh,vr,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro i j eq
  have aux (z : I) (hz : z∈({x,y}:Finset I)) (a : i≠z) (b : j≠z) : p i=p j :=
    congrArg p (inj z hz (mem_erase.mpr ⟨a,mem_univ _⟩) (mem_erase.mpr ⟨b,mem_univ _⟩) eq)
  by_cases ix : i=x
  · by_cases jy : j=y
    · rw [ix,jy,hit]
    exact aux y (by simp) (ix.symm ▸ ne) jy
  by_cases jx : j=x
  · by_cases iy : i=y
    · rw [iy,jx,hit]
    exact aux y (by simp) iy (jx.symm ▸ ne)
  exact aux x (by simp) ix jx

set_option maxHeartbeats 1400000 in
theorem moveHole (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (p : I→I)
    (x y : I) (ne : x≠y) (hit : p x=p y)
    (vr : (univ.image p).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (r : Fin 9→Q) (K : Finset I) (kc : K.card=2) :
    ∃ w : List α,w.length≤2*(H+1) ∧ ∃ j∈univ.image p,j∉K ∧
      ∀ i : Fin 9,p (c (M.evalFrom (r i) w))≠j := by
  classical
  let holes (m : ℕ):=(univ.image p).filter (fun j =>
    ∃ w : List α,w.length≤ m ∧ ∀ i : Fin 9,p (c (M.evalFrom (r i) w))≠j)
  have initial : 0<(holes 0).card := by
    let Y:=univ.image (fun i => p (c (r i)))
    have card : Y.card≤9:=card_image_le.trans (by simp)
    have sub : ¬univ.image p⊆Y:=fun h => by have := card_le_card h;omega
    obtain ⟨z,mem,out⟩:=not_subset.mp sub
    apply card_pos.mpr
    refine ⟨z,mem_filter.mpr ⟨mem,[],by simp,?_⟩⟩
    intro i eq
    apply out
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  have grow (m : ℕ) (low : 0<(holes m).card) (small : (holes m).card≤2) :
      (holes m).card<(holes (m+(H+1))).card := by
    let U:=univ.filter (fun i => p i∈holes m)
    have uf (i : I) : i∈U ↔ p i∈holes m := by simp [U]
    have pos : U.Nonempty := by
      obtain ⟨z,hz⟩:=card_pos.mp low
      obtain ⟨i,_,eq⟩:=mem_image.mp (mem_filter.mp hz).1
      exact ⟨i,(uf _).mpr (eq.symm ▸ hz)⟩
    have proper : U≠univ := by
      intro full
      have sub : univ.image p⊆holes m := by
        intro j hj
        obtain ⟨i,_,rfl⟩:=mem_image.mp hj
        exact (uf _).mp (full ▸ mem_univ _)
      have := card_le_card sub
      omega
    obtain ⟨i,hu,u,ul,out⟩:=exit U pos proper (by rw [uf,uf,hit])
    obtain ⟨_,w,wl,absent⟩:=mem_filter.mp ((uf _).mp hu)
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨mem,v,vl,off⟩:=mem_filter.mp hz
      exact mem_filter.mpr ⟨mem,v,by omega,off⟩
    intro back
    apply out
    apply (uf _).mpr
    apply back
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),w++(a::u),by simp;omega,?_⟩
    intro j eq
    rw [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] at eq
    exact absent j (kernel p (ret M e c u) x y ne hit vr (pres u ul) _ i eq)
  by_contra! no
  have small (m : ℕ) (bound : m≤2*(H+1)) : (holes m).card≤2 := by
    rw [←kc]
    apply card_le_card
    intro j hj
    obtain ⟨ok,w,wl,miss⟩:=mem_filter.mp hj
    by_contra outside
    obtain ⟨i,eq⟩:=no w (wl.trans bound) j ok outside
    exact miss i eq
  have a1:=grow 0 initial (small 0 (by omega))
  rw [zero_add] at a1
  have a2:=grow (H+1) (by omega) (small _ (by omega))
  have := small ((H+1)+(H+1)) (by omega)
  omega

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

set_option maxHeartbeats 1200000 in
theorem quotient9 (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C) :
    PairIn M 9 (C+v.length+2+2*(H+1)) := by
  let p:=ret M e c v
  let J:=univ.image p
  have jc : J.card=10:=vr
  let f : Fin 10 ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,jc])).symm
  obtain ⟨s,t,st,z,zl,eq⟩:=p10 (fun i => e (f i).val)
    (fun _ _ he => f.injective (Subtype.ext (ei he)))
  let K:Finset I:={(f s).val,(f t).val}
  have kc : K.card=2:=card_pair (fun h => st (f.injective (Subtype.ext h)))
  intro r _
  obtain ⟨w,wl,j,hj,absent,miss⟩:=moveHole M a e c entry p x y ne hit vr H pres exit r K kc
  let b:=w++(a::(v++[a]))
  have bl : b.length≤v.length+2+2*(H+1):=by simp [b];omega
  let g (i : Fin 9):=p (c (M.evalFrom (r i) w))
  have gate (i : Fin 9) : M.evalFrom (r i) b=e (g i) := by
    rw [show b=w++(a::(v++[a])) from rfl,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,
      DFA.evalFrom_of_append]
    exact entry _
  by_cases inj : Function.Injective g
  swap
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,h,eff,neq⟩:=inj
    exact ⟨i,h,neq,b,by omega,by rw [gate,gate,eff]⟩
  have all : univ.image g=J.erase j := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩:=mem_image.mp ha
      exact mem_erase.mpr ⟨miss i,mem_image_of_mem p (mem_univ _)⟩
    rw [card_erase_of_mem (show j∈J from hj),jc,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have cover (u : Fin 10) (hu : (f u).val∈K) : ∃ i,g i=(f u).val := by
    have member : (f u).val∈J.erase j:=mem_erase.mpr ⟨fun e => absent (e ▸ hu),(f u).property⟩
    rw [←all] at member
    obtain ⟨i,_,h⟩:=mem_image.mp member
    exact ⟨i,h⟩
  obtain ⟨i,hi⟩:=cover s (by simp [K])
  obtain ⟨h,hh⟩:=cover t (by simp [K])
  have ih : i≠h:=fun e => st (f.injective (Subtype.ext
    (hi.symm.trans ((congrArg g e).trans hh))))
  refine ⟨i,h,ih,b++z,by rw [List.length_append];omega,?_⟩
  rw [DFA.evalFrom_of_append _ _ b z,DFA.evalFrom_of_append _ _ b z,gate,gate,hi,hh]
  exact eq

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
theorem allPres (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H₀ H L : ℕ) (hl : H₀+H+1≤L)
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H₀ ∧ ret M e c u i∉U)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (univ.image (ret M e c v)).card=10 ∧
    (∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z') := by
  have qi : Fintype.card I=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card I-1) (L+v.length+3):= by rw [qi]; exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  have vr : (univ.image (ret M e c v)).card=10 := by
    have lower:=card_le_card (image_mono (ret M e c v) (subset_univ X))
    rw [card_image_iff.mpr inj] at lower
    have upper:=(univ.image (ret M e c v)).card_le_univ
    have lt : (univ.image (ret M e c v)).card≠(univ:Finset I).card:=by
      intro eq
      exact ne ((card_image_iff.mp eq) (mem_univ _) (mem_univ _) hit)
    rw [card_univ] at lt
    omega
  have test (w : List α) (wl : w.length≤L) :
      X.image (ret M e c w)=univ.erase x ∨ X.image (ret M e c w)=univ.erase y := by
    have ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I:=
      (congrArg (· + 1) (card_image_iff.mpr wi)).trans xc
    exact omits ne _ hit _ sz ok
  have xn : X.Nonempty:=card_pos.mp (by omega)
  have xp : X≠univ:=by intro eq;rw [eq,card_univ] at xc;omega
  obtain ⟨i,hi,w,wl,out⟩:=exit X xn xp
  have diff : X≠X.image (ret M e c w) := by
    intro same
    exact out (same ▸ mem_image_of_mem (ret M e c w) hi)
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have init:=omits ne _ hit X xc inj
    have dest:=test w (by omega)
    simp only [mem_insert,mem_singleton] at hz
    grind
  refine ⟨vr,?_⟩
  intro u ul z hz
  have ch : (univ.erase z).image (ret M e c u)=univ.erase x ∨
      (univ.erase z).image (ret M e c u)=univ.erase y := by
    rcases both z hz with init|dest
    · rw [←init]
      exact test u (by omega)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact test _ (by simp;omega)
  rcases ch with h|h
  · exact ⟨x,by simp,h⟩
  exact ⟨y,by simp,h⟩
end LongReturns.Window57

namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

theorem doubleCutCapacity (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (k H : ℕ) (kh : k≤H) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (xi : Invar M e c H X) :
    (ball M e univ k).card+2*(H-k)≤Fintype.card Q := by
  have yi : Invar M e c H Xᶜ := by intro w wl i;simp only [mem_compl,xi w wl i]
  have yn : Xᶜ.Nonempty := by
    obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
    exact ⟨i,mem_compl.mpr out⟩
  have yp : Xᶜ≠univ := by
    obtain ⟨i,hi⟩:=xn
    intro eq
    exact mem_compl.mp (show i∈Xᶜ from eq ▸ mem_univ _) hi
  have gx:=growAgain M reach e c onto k H kh X xn xp xi
  have gy:=growAgain M reach e c onto k H kh Xᶜ yn yp yi
  have low:=ballSum M e c k (X:=X) (Y:=Xᶜ) (fun w h => xi w (h.trans kh))
    (fun w h => yi w (h.trans kh)) disjoint_compl_right (union_compl X)
  have top:=ballSum M e c H xi yi disjoint_compl_right (union_compl X)
  have cap:=(ball M e univ H).card_le_univ
  omega

theorem reflectHoles (f : I→I) (x y : I) (ne : x≠y)
    (pres : ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image f=univ.erase z')
    (U : Finset I) (same : x∈U ↔ y∈U) (closed : ∀ i∈U,f i∈U) :
    ∀ i,f i∈U ↔ i∈U := by
  intro i
  refine ⟨?_,closed i⟩
  intro hi
  obtain ⟨z,hz,iz⟩ : ∃ z∈({x,y}:Finset I), i≠z := by
    by_cases eq : i=x
    · exact ⟨y,by simp,eq ▸ ne⟩
    exact ⟨x,by simp,eq⟩
  obtain ⟨t,ht,image⟩:=pres z hz
  have inj : Set.InjOn f ((univ.erase z : Finset I) : Set I) := by
    apply card_image_iff.mp
    rw [image,card_erase_of_mem (mem_univ t),card_erase_of_mem (mem_univ z)]
  have equal : z∈U ↔ t∈U := by
    simp only [mem_insert,mem_singleton] at hz ht
    grind
  have place (j : I) (jz : j≠z) : f j≠t := by
    have h : f j∈(univ.erase z).image f := mem_image_of_mem _ (mem_erase.mpr ⟨jz,mem_univ _⟩)
    rw [image] at h
    exact (mem_erase.mp h).1
  have sub : U.erase z⊆univ.erase z := erase_subset_erase _ (subset_univ U)
  have onto : (U.erase z).image f=U.erase t := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
      obtain ⟨jz,ju⟩:=mem_erase.mp hj
      exact mem_erase.mpr ⟨place j jz,closed j ju⟩
    rw [card_image_iff.mpr (inj.mono (show (U.erase z : Set I)⊆↑(univ.erase z) from sub))]
    by_cases hz : z∈U
    · rw [card_erase_of_mem hz,card_erase_of_mem (equal.mp hz)]
    rw [erase_eq_of_notMem hz,erase_eq_of_notMem (mt equal.mpr hz)]
  have pre : f i∈(U.erase z).image f := by rw [onto];exact mem_erase.mpr ⟨place i iz,hi⟩
  obtain ⟨j,hj,eq⟩:=mem_image.mp pre
  have ji : j=i := inj (sub hj) (mem_erase.mpr ⟨iz,mem_univ _⟩) eq
  exact ji ▸ (mem_erase.mp hj).2

end LongReturns.SplitWindow

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private def DoublePiece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (S : Finset (Fin 11)) := S.Nonempty ∧ S≠univ ∧ Invar M e c k S

omit [Fintype Q] [DecidableEq Q] in
private theorem breakDoublePiece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : DoublePiece M e c k S) (no : ¬Cell M e c k S) :
    ∃ A C : Finset (Fin 11), DoublePiece M e c k A ∧ DoublePiece M e c k C ∧
      A.card+C.card=S.card ∧
      Disjoint A C ∧ A ∪ C=S := by
  classical
  obtain ⟨sn,sp,si⟩:=ps
  have miss : ¬∀ i∈S,∀ j∈S,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j :=
    fun all => no ⟨sn,sp,si,all⟩
  push Not at miss
  obtain ⟨i,hi,j,hj,miss⟩:=miss
  let D:=action M e c k
  let A:=univ.filter (fun t => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have ai : i∈A:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have aj : j∉A:=by
    intro h
    obtain ⟨w,eq⟩:=(mem_filter.mp h).2
    exact miss w eq
  have asub : A⊆S := by
    intro t ht
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    clear ht
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (si g.val g.property _).mpr ih
  have ast : Invar M e c k A := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro t ht g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  let C:=S\A
  have cst : Invar M e c k C:=by
    intro u ul t
    simp only [C,mem_sdiff,si u ul t,ast u ul t]
  have an : A.Nonempty:=⟨i,ai⟩
  have cn : C.Nonempty:=⟨j,mem_sdiff.mpr ⟨hj,aj⟩⟩
  have ap : A≠univ:=fun eq => aj (eq ▸ mem_univ _)
  have cp : C≠univ:=fun eq => (mem_sdiff.mp (show i∈C from eq ▸ mem_univ _)).2 ai
  have lab : A.card+C.card=S.card :=
    (Nat.add_comm _ _).trans (by rw [show C=S\A from rfl,card_sdiff_of_subset asub,Nat.sub_add_cancel (card_le_card asub)])
  exact ⟨A,C,⟨an,ap,ast⟩,⟨cn,cp,cst⟩,lab,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),
    union_sdiff_of_subset asub⟩

private theorem priceDoublePiece (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : DoublePiece M e c k S)
    (bound : (ball M e S k).card<S.card+2*k) :
    Cell M e c k S := by
  by_contra no
  obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ps no
  have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
  have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
  have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
  omega

set_option maxHeartbeats 1600000 in
theorem pairOrDoubleExit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k H : ℕ) (lk : l≤k) (kh : k≤H) (size : Fintype.card Q<11+2*k+l+2*H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset (Fin 11)),
      ∃ z'∈({x,y}:Finset (Fin 11)), (univ.erase z).image (ret M e c u)=univ.erase z') :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    (∀ U : Finset (Fin 11),U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U) := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]

  have sy : Invar M e c l {y} := by
    have eq : ({y} : Finset (Fin 11))=B\{x} := by
      ext i
      simp only [B,mem_insert,mem_singleton,mem_sdiff]
      grind
    rw [eq]
    intro u ul i
    simp only [mem_sdiff,ss u ul i,B,st u (ul.trans lk) i]
  have price : B.card+k+l≤(ball M e B k).card := by
    have op (i : Fin 11) : ({i} : Finset (Fin 11))≠univ:=by
      intro eq
      have h:=congrArg Finset.card eq
      rw [card_singleton,card_univ,Fintype.card_fin] at h
      omega
    have gx:=growBall M reach e c ei onto l {x} (singleton_nonempty _) (op _) ss
    have gy:=growBall M reach e c ei onto l {y} (singleton_nonempty _) (op _) sy
    rw [card_singleton] at gx gy
    have gxy:=ballSum M e c l ss sy (by simp [ne]) (show ({x}:Finset (Fin 11))∪{y}=B by simp [B])
    have bg:=growAgain M reach e c onto l k lk B ⟨x,mem_insert_self _ _⟩ bp st
    omega
  by_cases cap : (ball M e S k).card<S.card+3*k
  · left
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,priceDoublePiece M reach e c ei onto k perm A pa (by omega),
      priceDoublePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  intro U un up same
  by_contra! bad
  have ui : Invar M e c H U := by
    intro w wl
    exact reflectHoles _ x y ne (pres w wl) U same (fun i hi => bad i hi w wl)
  have bound:=doubleCutCapacity M reach e c onto k H kh U un up ui
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega

set_option maxHeartbeats 1600000 in
theorem freeLower (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    11+4*k≤(ball M e univ k).card := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]

  have price:=growBall M reach e c ei onto k B ⟨x,mem_insert_self _ _⟩ bp st
  by_cases cap : (ball M e S k).card<S.card+3*k
  · left
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,priceDoublePiece M reach e c ei onto k perm A pa (by omega),
      priceDoublePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega

end LongReturns.Window55

namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
private theorem extendBall (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (l k : ℕ) (lk : l≤k) (X : Finset I) (xn : X.Nonempty)
    (proper : ball M e X k≠univ) :
    (ball M e X l).card+(k-l)≤(ball M e X k).card := by
  have bn : (ball M e X l).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  apply short_ball M reach (ball M e X l) _ bn proper
  intro q hq u ul
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
  exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w++u,by simp;omega,DFA.evalFrom_of_append _ _ _ _⟩

omit [Fintype I] in
private theorem pieces (M : DFA α Q) (e : I→Q) (k : ℕ) (A B X : Finset I)
    (un : A∪B=X) (dis : Disjoint (ball M e A k) (ball M e B k)) :
    (ball M e A k).card+(ball M e B k).card=(ball M e X k).card := by
  rw [←card_union_of_disjoint dis]
  congr 1
  ext q
  rw [mem_union,ball_mem,ball_mem,ball_mem,←un]
  constructor
  · rintro (⟨i,h,w⟩|⟨i,h,w⟩)
    · exact ⟨i,mem_union.mpr (.inl h),w⟩
    exact ⟨i,mem_union.mpr (.inr h),w⟩
  rintro ⟨i,h,w⟩
  rcases mem_union.mp h with x|y
  · exact Or.inl ⟨i,x,w⟩
  exact Or.inr ⟨i,y,w⟩

set_option maxHeartbeats 1200000 in
theorem lateSwitch (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (onto : Function.Surjective c)
    (size : Fintype.card Q=74) (mass : 35≤(ball M e univ 6).card)
    (x y : Fin 11) (ne : x≠y)
    (fx : ∀ w : List α,w.length≤6 → ret M e c w x=x)
    (closed : ∀ i∈(univ.erase x),∀ w : List α,w.length≤39 → ret M e c w i∈univ.erase x)
    (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U)
    (ui : Invar M e c 22 U) : False := by
  let X:=univ.erase x
  let A:=X∩U
  let B:=X\U
  have nx : X.Nonempty:=⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
  have na : A.Nonempty := by
    obtain ⟨i,h⟩:=un
    by_cases eq : i=x
    · exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,same.mp (eq ▸ h)⟩⟩
    exact ⟨i,mem_inter.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,h⟩⟩
  have nb : B.Nonempty := by
    obtain ⟨i,h⟩ : ∃ i,i∉U := by by_contra! all;exact up (eq_univ_of_forall all)
    by_cases eq : i=x
    · exact ⟨y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mt same.mpr (eq ▸ h)⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,h⟩⟩
  have sum (k : ℕ) (kl : k≤22) :
      (ball M e A k).card+(ball M e B k).card=(ball M e X k).card := by
    apply pieces M e k A B X
    · ext i
      simp only [A,B,mem_union,mem_inter,mem_sdiff]
      tauto
    apply disjoint_left.mpr
    intro q ha hb
    obtain ⟨i,hi,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp ha
    obtain ⟨j,hj,v,vl,vj⟩:=(ball_mem _ _ _ _ _).mp hb
    have cin : c q∈U := wi ▸ (ui w (wl.trans kl) i).mpr (mem_inter.mp hi).2
    rw [←vj] at cin
    exact (mem_sdiff.mp hj).2 ((ui v (vl.trans kl) j).mp cin)
  have proper (S : Finset (Fin 11)) (sub : S⊆X) (k : ℕ) (kl : k≤39) :
      ball M e S k≠univ := by
    obtain ⟨q,cq⟩:=onto x
    intro all
    obtain ⟨i,h,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp (show q∈ball M e S k from all ▸ mem_univ _)
    exact (mem_erase.mp (closed i (sub h) w (wl.trans kl))).1 ((congrArg c wi).trans cq)
  have ga:=extendBall M reach e 6 22 (by decide) A na (proper _ inter_subset_left _ (by decide))
  have gb:=extendBall M reach e 6 22 (by decide) B nb (proper _ sdiff_subset _ (by decide))
  have gx:=extendBall M reach e 22 39 (by decide) X nx (proper _ Subset.rfl _ le_rfl)
  have sx:=sum 6 (by decide)
  have sy:=sum 22 le_rfl
  have dis (k : ℕ) (kl : k≤39) : Disjoint (ball M e {x} 6) (ball M e X k) := by
    apply disjoint_left.mpr
    intro q hx hv
    obtain ⟨i,hi,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp hx
    obtain ⟨j,hj,v,vl,vj⟩:=(ball_mem _ _ _ _ _).mp hv
    rw [mem_singleton.mp hi] at wi
    exact (mem_erase.mp (closed j hj v (vl.trans kl))).1
      ((congrArg c (vj.trans wi.symm)).trans (fx w wl))
  have all:=pieces M e 6 {x} X univ (by ext i;simp [X]) (dis _ (by decide))
  have cap:=(ball M e {x} 6 ∪ ball M e X 39).card_le_univ
  rw [card_union_of_disjoint (dis _ le_rfl)] at cap
  omega

end LongReturns.SplitWindow

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar ball reflectHoles lateSwitch)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
private theorem erasuresPres (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H₀ H L : ℕ) (hl : H₀+H+1 ≤ L)
    (exit : ∀ z∈({x,y}:Finset I),
      ∃ i∈univ.erase z,∃ u : List α,u.length ≤ H₀ ∧ ret M e c u i∉univ.erase z)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (univ.image (ret M e c v)).card=10 ∧
    (∀ u : List α,u.length ≤ H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z') := by
  have qi : Fintype.card I=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card I-1) (L+v.length+3):= by rw [qi]; exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  have vr : (univ.image (ret M e c v)).card=10 := by
    have lower:=card_le_card (image_mono (ret M e c v) (subset_univ X))
    rw [card_image_iff.mpr inj] at lower
    have upper:=(univ.image (ret M e c v)).card_le_univ
    have lt : (univ.image (ret M e c v)).card≠(univ:Finset I).card:=by
      intro eq
      exact ne ((card_image_iff.mp eq) (mem_univ _) (mem_univ _) hit)
    rw [card_univ] at lt
    omega
  have test (w : List α) (wl : w.length ≤ L) :
      X.image (ret M e c w)=univ.erase x ∨ X.image (ret M e c w)=univ.erase y := by
    have ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I:=
      (congrArg (· + 1) (card_image_iff.mpr wi)).trans xc
    exact omits ne _ hit _ sz ok
  obtain ⟨i,hi,w,wl,out⟩ : ∃ i∈X,∃ w : List α,w.length ≤ H₀ ∧ ret M e c w i∉X := by
    rcases omits ne _ hit X xc inj with init|init
    · rw [init]
      exact exit x (by simp)
    rw [init]
    exact exit y (by simp)
  have diff : X≠X.image (ret M e c w) := by
    intro same
    exact out (same ▸ mem_image_of_mem (ret M e c w) hi)
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have init:=omits ne _ hit X xc inj
    have dest:=test w (by omega)
    simp only [mem_insert,mem_singleton] at hz
    grind
  refine ⟨vr,?_⟩
  intro u ul z hz
  have ch : (univ.erase z).image (ret M e c u)=univ.erase x ∨
      (univ.erase z).image (ret M e c u)=univ.erase y := by
    rcases both z hz with init|dest
    · rw [←init]
      exact test u (by omega)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact test _ (by simp;omega)
  rcases ch with h|h
  · exact ⟨x,by simp,h⟩
  exact ⟨y,by simp,h⟩

set_option maxHeartbeats 2400000 in
theorem smallNine [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (size : Fintype.card Q=74)
    (rows : (k=6 ∧ L=63) ∨ (k=7 ∧ L=61) ∨ (k=8 ∧ L=60))
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset I)ᶜ)
    (fx : ∀ u : List α,u.length ≤ 3 → ret M e c u x=x)
    (fail : ¬PairIn M 10 (L+v.length+3)) (C : ℕ) (p10 : PairIn M 10 C) :
    (∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ) ∨
    PairIn M 9 (C+v.length+2+2*(31-k+1)) := by
  let split := ∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ
  let cost:=C+v.length+2+2*(31-k+1)
  let cuts (t : ℕ):=∀ z∈({x,y}:Finset I),
    ∃ i∈univ.erase z,∃ u : List α,u.length ≤ t ∧ ret M e c u i∉univ.erase z
  have run (l t H : ℕ) (lk : l ≤ k) (kh : k ≤ H) (hl : t+H+1 ≤ L) (upper : H ≤ 31-k)
      (room : Fintype.card Q<11+2*k+l+2*H)
      (fix : ∀ u : List α,u.length ≤ l → ret M e c u x=x)
      (tests : cuts t) : split ∨ PairIn M 9 cost := by
    obtain ⟨vr,pres⟩:=erasuresPres M a e c entry v x y ne hit t H L hl tests fail
    rcases pairOrDoubleExit M reach e c ei onto l k H lk kh room perm x y ne fix st no pres with p|exit
    · exact Or.inl p
    exact Or.inr (SplitWindow.relax (quotient9 M a e c ei entry v x y ne hit vr H pres exit C p10)
      (by unfold cost;omega))
  by_cases fixed : ∀ u : List α,u.length ≤ k → ret M e c u x=x
  swap
  · push Not at fixed
    obtain ⟨w,wl,move⟩:=fixed
    have right : ret M e c w x=y := by
      have h:=(st w wl x).mpr (mem_insert_self _ _)
      exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
    have left : ret M e c w y=x := by
      have h:=(st w wl y).mpr (by simp)
      exact (mem_insert.mp h).resolve_right (fun z => ne (perm w wl (right.trans (mem_singleton.mp z).symm)))
    apply run 3 k (31-k) (by omega) (by omega) (by omega) le_rfl (by omega) fx
    intro z hz
    rcases mem_insert.mp hz with eq|eq
    · rw [eq]
      exact ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,w,wl,by rw [left];simp⟩
    rw [mem_singleton.mp eq]
    exact ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,w,wl,by rw [right];simp⟩
  by_cases early : cuts (L-24)
  · exact run k (L-24) 23 le_rfl (by omega) (by omega) (by omega) (by omega) fixed early
  rcases pairOrAll M reach e c ei onto k k (64-4*k) le_rfl (by omega) (by omega)
      perm x y ne fixed st no with p|all
  · exact Or.inl p
  unfold cuts at early
  push Not at early
  obtain ⟨z,hz,closed⟩:=early
  have nx : (univ.erase z).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  have px : univ.erase z ≠ univ := fun eq => notMem_erase z univ (by rw [eq]; exact mem_univ _)
  have late : L-24<64-4*k := by
    obtain ⟨i,hi,w,wl,out⟩:=all _ nx px
    by_contra! small
    exact out (closed i hi w (wl.trans small))
  have k6 : k=6:=by omega
  have l63 : L=63:=by omega
  subst k L
  rcases freeLower M reach e c ei onto 6 perm x y ne st no with p|mass
  · exact Or.inl p
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (64-4*6) 22 63 (by decide) all fail
  have fy (w : List α) (wl : w.length ≤ 6) : ret M e c w y=y := by
    have h:=(st w wl y).mpr (by simp)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left (fun eq =>
      ne (perm w wl ((fixed w wl).trans eq.symm))))
  have exit (U : Finset I) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
      ∃ i∈U,∃ u : List α,u.length ≤ 22 ∧ ret M e c u i∉U := by
    by_contra! bad
    have ui : Invar M e c 22 U := by
      intro w wl
      exact reflectHoles _ x y ne (pres w wl) U same (fun i hi => bad i hi w wl)
    rcases mem_insert.mp hz with eq|eq
    · rw [eq] at closed
      exact lateSwitch M reach e c onto size mass x y ne fixed closed U un up same ui
    rw [mem_singleton.mp eq] at closed
    exact lateSwitch M reach e c onto size mass y x ne.symm fy closed U un up same.symm ui
  exact Or.inr (SplitWindow.relax (quotient9 M a e c ei entry v x y ne hit vr 22 pres exit C p10) (by omega))

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem pushReturn {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    {P T : ℕ} (cost : P+v.length+1≤T) {i j : I}
    (h : Cheap M P (e (ret M e c v i)) (e (ret M e c v j))) :
    Cheap M T (e i) (e j) := by
  have gate (t : I) : M.evalFrom (e t) (v++[a])=e (ret M e c v t) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  obtain ⟨w,wl,eq⟩:=h
  exact ⟨(v++[a])++w,by simp;omega,by rw [DFA.evalFrom_of_append _ _ (v++[a]) w,DFA.evalFrom_of_append _ _ (v++[a]) w,gate,gate];exact eq⟩

omit [Fintype Q] in
theorem common {M : DFA α Q} {e : I→Q} {P : ℕ} (p3 : PairIn M 3 P)
    {i j z : I} (u : Blocked M e P i z) (t : Blocked M e P j z) :
    Cheap M P (e i) (e j) := by
  have paint:=OddCycle.pull M e _ _ (OddCycle.fourPaint M P p3)
  have small : ({z,i,j} : Finset I).card≤4 := by
    have h:=card_insert_le z ({i,j} : Finset I)
    have g:=card_insert_le i ({j} : Finset I)
    rw [card_singleton] at g
    omega
  obtain ⟨col,ok⟩:=paint _ small
  have zi : col i≠col z:=fun eq => u (ok i (by simp) z (by simp) eq)
  have zj : col j≠col z:=fun eq => t (ok j (by simp) z (by simp) eq)
  exact ok i (by simp) j (by simp) (by omega)

omit [Fintype Q] [DecidableEq Q] in
theorem collapseEdge {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    {v : List α} {x y : I} (hit : ret M e c v x=ret M e c v y)
    (st : Invar M e c k ({x,y}:Finset I))
    {U : Finset I} (cu : Cell M e c k U)
    {P T : ℕ} (cost : P+v.length+1+(U.card-1)*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈({x,y}:Finset I),Blocked M e T i j) :
    ∀ i∈U,Blocked M e P (ret M e c v i) (ret M e c v x) := by
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro t ht
  let D:=action M e c k
  obtain ⟨v',vh⟩:=cu.2.2.2 i hi t ht
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit D i (U.erase t)
    ⟨v',by change (action M e c k).evalFrom i v'∉U.erase t;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem ht] at wl
  have atT : D.evalFrom i w=t := by
    by_contra no
    exact out (mem_erase.mpr ⟨no,cellWord cu i hi w⟩)
  have stay (l : List (Letter α k)) : D.evalFrom j l∈({x,y}:Finset I) := by
    induction l using List.reverseRecOn with
    | nil => exact hj
    | append_singleton l g ih =>
      rw [DFA.evalFrom_of_append]
      exact (st g.val g.property _).mpr ih
  have atX : ret M e c v (D.evalFrom j w)=ret M e c v x := by
    rcases mem_insert.mp (stay w) with h|h
    · rw [h]
    rw [mem_singleton.mp h,hit]
  have h:=pushHard entry cost wl ed
  intro cheap
  apply h
  apply pushReturn entry v (P:=P) le_rfl
  change Cheap M P (e (ret M e c v (D.evalFrom i w))) (e (ret M e c v (D.evalFrom j w)))
  rw [atT,atX]
  exact cheap

theorem amounts (p q : ℕ) (pos : 0<p) (other : 0<q) (total : p+q=9) :
    p*q-1≤19 ∧ (Nat.Coprime p q ∨ (p=3 ∧ q=6 ∨ p=6 ∧ q=3)) := by
  have up : p≤8:=by omega
  have eq : q=9-p:=by omega
  rw [eq]
  interval_cases p <;> decide
end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem commonFour {M : DFA α Q} {e : I→Q} {D : ℕ} (p4 : PairIn M 4 D)
    (g : Fin 3→I) (z : I) (spoke : ∀ i,Blocked M e D (g i) z) :
    ¬∀ i j,i≠j → Blocked M e D (g i) (g j) := by
  intro hard
  let b : Fin 4 → I := Fin.cons z g
  have block (i j : Fin 4) (ne : i≠j) : Blocked M e D (b i) (b j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => simpa [b] using (spoke j).rev
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [b] using spoke i
      | succ j => simpa [b] using hard i j (fun h => ne (congrArg Fin.succ h))
  have inj : Function.Injective (fun i => e (b i)) := by
    intro i j eq
    by_contra ne
    exact block i j ne (by change e (b i)=e (b j) at eq; rw [eq]; exact Cheap.refl _ _ _)
  obtain ⟨i,j,ne,h⟩:=p4 _ inj
  exact block i j ne h

omit [Fintype Q] [DecidableEq Q] in
theorem noTriple {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    {D E : ℕ} (p4 : PairIn M 4 D) (cost : D+v.length+1≤E)
    (g : Fin 3→I) (z : I)
    (spoke : ∀ i,Blocked M e D (ret M e c v (g i)) z) :
    ¬∀ i j,i≠j → Blocked M e E (g i) (g j) := by
  intro hard
  apply commonFour p4 (fun i => ret M e c v (g i)) z spoke
  intro i j ne h
  exact hard i j ne (pushReturn entry v cost h)

omit [DecidableEq Q] in
theorem tripleCount (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (E : ℕ) (B : Finset I) (pos : B.Nonempty)
    (cheap : Clique M e E B)
    (test : (∀ g : Fin 3→I,(∀ i j,i≠j → Blocked M e E (g i) (g j)) → ∃ i,g i∈B) ∨
      (∀ g : Fin 3→I,(∀ i j,i≠j → Blocked M e E (g i) (g j)) → ∀ i,g i∉B)) :
    PairIn M 3 (E+Fintype.card Q) := by
  obtain ⟨x,hx⟩:=pos
  rcases test with some | none
  · let f (i : I) : ℚ := if i∈B then 2 else -1
    apply affine M hs reach a e c onto entry E 3 (by decide) f ⟨x,by simp [f,hx]⟩
    intro g hard
    obtain ⟨j,hj⟩:=some g hard
    have eq (i : Fin 3) : g i∈B ↔ i=j := by
      refine ⟨fun hu => ?_,fun h => h.symm ▸ hj⟩
      by_contra ne
      exact hard i j ne (cheap _ hu _ hj)
    have form (i : Fin 3) : f (g i) = (if i=j then (3:ℚ) else 0)-1 := by
      unfold f
      simp only [eq]
      split <;> norm_num
    simp [form,sum_sub_distrib]
  · let f (i : I) : ℚ := if i∈B then 1 else 0
    apply affine M hs reach a e c onto entry E 3 (by decide) f ⟨x,by simp [f,hx]⟩
    intro g hard
    exact sum_eq_zero (fun i _ => if_neg (none g hard i))

end LongReturns.Window57

namespace LongReturns.Window57
open Finset CommonCore
variable {I : Type} [Fintype I] [DecidableEq I]

def layers (h : ℕ) := h*(h+3)/2

theorem layers_succ (h : ℕ) : layers (h+1)=layers h+(h+2) := by
  unfold layers
  rw [show (h+1)*(h+1+3)=h*(h+3)+2*(h+2) by ring]
  omega

def PushLayer (R : ℕ→I→I→Prop) :=
  ∀ m : ℕ,∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (g : I→I) (i : I), i∈U ∧ g i∉U ∧ (∀ j,g j=g i → j=i) ∧
      ∀ a b,R m (g a) (g b) → R (m+1) a b

omit [Fintype I] [DecidableEq I] in
private theorem restrictHardHajnalEscape {R : ℕ→I→I→Prop}
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    {X : Finset I} {m n : ℕ} (le : m≤n) (hard : Independent (R n) X) :
    Independent (R m) X :=
  fun i hi j hj ne h => hard i hi j hj ne (more m n le i j h)

omit [Fintype I] in
private theorem moveHardHajnalEscape {R : ℕ→I→I→Prop}
    (refl : ∀ m i,R m i i) {m : ℕ} {g : I→I}
    (push : ∀ a b,R m (g a) (g b) → R (m+1) a b)
    {X : Finset I} (hard : Independent (R (m+1)) X) :
    (X.image g).card=X.card ∧ Independent (R m) (X.image g) := by
  constructor
  · apply card_image_iff.mpr
    intro i hi j hj eq
    by_contra ne
    exact hard i hi j hj ne (push i j (by rw [eq];exact refl _ _))
  intro x hx y hy ne h
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
  exact hard i hi j hj (fun eq => ne (congrArg g eq)) (push _ _ h)

set_option maxHeartbeats 1400000 in
theorem hajnalStep (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : PushLayer R)
    (m h : ℕ) (pos : 0<h) (small : 2*h<Fintype.card I)
    (cap : ∀ X : Finset I,Independent (R m) X → X.card+h≤Fintype.card I) :
    ∀ X : Finset I,Independent (R (m+(h+1))) X → X.card+(h+1)≤Fintype.card I := by
  classical
  intro X hard
  by_contra! large
  have up:=cap X (restrictHardHajnalEscape more (by omega) hard)
  have xc : X.card=Fintype.card I-h:=by omega
  let F (j : ℕ):=univ.filter (fun Y : Finset I =>
    Y.card=X.card ∧ Independent (R (m+j)) Y)
  have incl {i j : ℕ} (ij : i≤j) : F j⊆F i := by
    intro Y hy
    obtain ⟨ok,cc,ind⟩:=mem_filter.mp hy
    exact mem_filter.mpr ⟨ok,cc,restrictHardHajnalEscape more (by omega) ind⟩
  have xmem : X∈F (h+1) := mem_filter.mpr ⟨mem_univ _,rfl,hard⟩
  let holes (j : ℕ) := univ.filter (fun i => ∃ Y∈F j,i∉Y)
  have hiff (i : I) (j : ℕ) : i∈holes j ↔ ∃ Y∈F j,i∉Y := by simp [holes]
  have bottom : h≤(holes (h+1)).card := by
    have sub : Xᶜ⊆holes (h+1) := fun i hi => (hiff _ _).mpr ⟨X,xmem,mem_compl.mp hi⟩
    have b:=card_le_card sub
    rw [card_compl] at b
    omega
  obtain ⟨C,U,all,_,bound⟩:=hajnal (R m) X.card
    (fun Y hy => by have :=cap Y hy;omega)
    (F 0) ⟨X,incl (by omega) xmem⟩ (fun Y hy => (mem_filter.mp hy).2)
  have top : (holes 0).card≤2*h := by
    have sub : holes 0⊆Cᶜ := by
      intro i hi
      obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
      exact mem_compl.mpr (fun inside => off ((all i).mp inside Y mem))
    have b:=card_le_card sub
    rw [card_compl] at b
    have := U.card_le_univ
    omega
  have step (j : ℕ) (jl : j≤h) : (holes (j+1)).card<(holes j).card := by
    have pos' : (holes (j+1)).Nonempty := by
      have sub : holes (h+1)⊆holes (j+1) := by
        intro i hi
        obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
        exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
      exact (card_pos.mp (by omega : 0<(holes (h+1)).card)).mono sub
    have proper : holes (j+1)≠univ := by
      have sub : holes (j+1)⊆holes 0 := by
        intro i hi
        obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
        exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
      intro eq
      have b:=card_le_card sub
      rw [eq,card_univ] at b
      omega
    obtain ⟨g,i,hi,out,uniq,push⟩:=shift (m+j) (holes (j+1)) pos' proper
    apply card_lt_card
    constructor
    · intro t ht
      obtain ⟨Y,mem,off⟩:=(hiff _ _).mp ht
      exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
    intro back
    obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
    obtain ⟨_,yc,yh⟩:=mem_filter.mp mem
    rw [←Nat.add_assoc] at yh
    obtain ⟨eq,ind⟩:=moveHardHajnalEscape refl push yh
    apply out
    apply back
    apply (hiff _ _).mpr
    refine ⟨Y.image g,mem_filter.mpr ⟨mem_univ _,eq.trans yc,ind⟩,?_⟩
    intro bad
    obtain ⟨z,hz,e⟩:=mem_image.mp bad
    exact off (uniq z e ▸ hz)
  have count (j : ℕ) (jl : j≤h+1) : (holes j).card+j≤2*h := by
    induction j with
    | zero => simpa using top
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega)
      omega
  have :=count (h+1) le_rfl
  omega

theorem hajnalEscape (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : PushLayer R)
    (start : ∃ x y,x≠y ∧ R 0 x y)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    ∀ X : Finset I,Independent (R (layers h)) X → X.card+h<Fintype.card I := by
  induction h with
  | zero =>
    intro X hard
    obtain ⟨x,y,ne,e⟩:=start
    have lt : X⊂univ := by
      refine ⟨subset_univ _,?_⟩
      intro full
      exact hard x (full (mem_univ _)) y (full (mem_univ _)) ne e
    simpa using card_lt_card lt
  | succ h ih =>
    have prev:=ih (by omega)
    rw [layers_succ]
    intro X hard
    have :=hajnalStep R refl more shift (layers h) (h+1) (by omega) small
      (fun Y hy => by have :=prev Y hy;omega) X hard
    omega

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 CommonCore
open SplitWindow (inc)
variable {α Q : Type} [DecidableEq Q]

private theorem tenSize (p q : ℕ) (sum : p+q=9) : p*(q/2)≤10 := by
  have b : p≤9:=by omega
  rw [show q=9-p by omega]
  interval_cases p <;> decide

omit [DecidableEq Q] in
private theorem reverseExit {M : DFA α Q} {e : I→Q} {c : Q→I} {k : ℕ}
    {V : Finset I} (cv : Cell M e c k V)
    (W : Finset V) (pos : W.Nonempty) (proper : W≠univ) :
    ∃ (g : Letter α k) (i : V),i∉W ∧
      (⟨(action M e c k).step i.val g,cellStep cv _ i.property g⟩:V)∈W := by
  obtain ⟨i,_,off⟩:=not_subset.mp (show ¬univ⊆W from
    fun f => proper (Subset.antisymm (subset_univ _) f))
  obtain ⟨j,hj⟩:=pos
  obtain ⟨w,eq⟩:=cv.2.2.2 _ i.property _ j.property
  by_contra! all
  have no (u : List (Letter α k)) :
      (⟨(action M e c k).evalFrom i.val u,cellWord cv _ i.property u⟩:V)∉W := by
    induction u using List.reverseRecOn with
    | nil => exact off
    | append_singleton w g ih =>
      have h:=all g ⟨_,cellWord cv _ i.property w⟩ ih
      exact (show (⟨(action M e c k).evalFrom i.val (w++[g]),cellWord cv _ i.property _⟩:V)=
        ⟨_,cellStep cv _ (cellWord cv _ i.property w) g⟩ from
          Subtype.ext (by simp only [DFA.evalFrom_of_append];rfl)).symm ▸ h
  apply no w
  rwa [show (⟨_,cellWord cv _ i.property w⟩:V)=j from Subtype.ext eq]

set_option maxHeartbeats 1700000 in
private theorem halfRow {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {V : Finset I} (cv : Cell M e c k V) (size : V.card≤8)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+10*(k+1)≤T)
    {x y : I} (hx : x∈V) (hy : y∈V) (no : Blocked M e T x y)
    (z : I) (X : Finset V) (bad : ∀ t∈X,Blocked M e P z t.val) :
    X.card≤V.card/2 := by
  let R (m : ℕ) (i j : V):= i=j ∨
    ∀ d : ℕ,d+m*(k+1)≤T → Blocked M e d i.val j.val
  have refl (m : ℕ) (i : V) : R m i i:=Or.inl rfl
  have more (m n : ℕ) (le : m≤n) (i j : V) (h : R m i j) : R n i j:=by
    exact h.imp_right (fun b d dc => b d
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans dc))
  have start : ∃ x y,x≠y ∧ R 0 x y := by
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_,Or.inr ?_⟩
    · intro eq
      have h : x=y:=congrArg Subtype.val eq
      exact no (by rw [h];exact Cheap.refl _ _ _)
    exact fun d dc h => no (inc h (by omega))
  have shift : PushLayer R := by
    intro m W pos proper
    obtain ⟨g,i,off,inside⟩:=reverseExit cv W pos proper
    let f (t : V) : V := ⟨_,cellStep cv _ t.property g⟩
    have inj : Function.Injective f := by
      intro a b eq
      exact Subtype.ext (perm g.val g.property (congrArg Subtype.val eq))
    let F:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨F.symm,F i,inside,by simpa using off,fun _ eq => F.symm.injective eq,?_⟩
    intro u v edge
    rcases edge with eq|b
    · exact Or.inl (F.symm.injective eq)
    right
    intro d dc
    have h:=b (d+1*(k+1)) (by rw [Nat.add_mul] at dc;omega)
    have hard:=pushHard entry (R:=d) (N:=1) le_rfl (w:=[g]) le_rfl h
    change Blocked M e d (F (F.symm u)).val (F (F.symm v)).val at hard
    simpa using hard
  let h:=(V.card-1)/2
  have vc : Fintype.card V=V.card:=Fintype.card_coe _
  have vp:=card_pos.mpr cv.1
  have small : 2*h<Fintype.card V:=by dsimp [h];omega
  have pay : layers h≤10 := by
    have b : h≤3:=by dsimp [h];omega
    interval_cases h <;> decide
  have ind : Independent (R (layers h)) X := by
    intro i hi j hj ne edge
    have left : Blocked M e P i.val z:=fun c => bad i hi c.symm
    have right : Blocked M e P j.val z:=fun c => bad j hj c.symm
    exact (edge.resolve_left ne) P
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ pay) _).trans cost)
      (common p3 left right)
  have b:=hajnalEscape R refl more shift start h small X ind
  dsimp [h] at b
  omega

set_option maxHeartbeats 1400000 in
theorem tenAcross {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {U V : Finset I} (cu : Cell M e c k U) (cv : Cell M e c k V)
    (cop : Nat.Coprime U.card V.card) (sum : U.card+V.card=9)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+10*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈V,Blocked M e T i j) :
    Clique M e T V := by
  classical
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro x hx y hy
  by_contra no
  let K:=(U ×ˢ V).filter (fun p => Blocked M e P p.1 p.2)
  have sub : K⊆U ×ˢ V:=filter_subset _ _
  have row (z : I) : (K.filter (fun p => p.1=z)).card≤V.card/2 := by
    let X:=univ.filter (fun t : V => Blocked M e P z t.val)
    have ub:=halfRow entry perm cv (by have :=card_pos.mpr cu.1;omega) p3 cost hx hy no z X
      (fun t ht => (mem_filter.mp ht).2)
    have low : K.filter (fun p => p.1=z)⊆X.image (fun t : V => (z,t.val)) := by
      rintro ⟨r,s⟩ mem
      obtain ⟨hm,eq⟩:=mem_filter.mp mem
      change r=z at eq
      subst r
      obtain ⟨sv,h⟩:=mem_filter.mp hm
      exact mem_image.mpr ⟨⟨s,(mem_product.mp sv).2⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    exact (card_le_card low).trans (card_image_le.trans ub)
  have kc : K.card≤10 := by
    rw [card_eq_sum_card_fiberwise (s:=K) (t:=U) (f:=Prod.fst)
      (fun z hz => (mem_product.mp (sub hz)).1)]
    have c:=sum_le_sum (s:=U) (fun z (_:z∈U) => row z)
    simp only [sum_const,nsmul_eq_mul] at c
    exact c.trans (tenSize _ _ sum)
  have toV : ∃ r∈V,Cheap M P (e i) (e r) := by
    by_contra! off
    have l : Blocked M e P x i:=fun c => off x hx c.symm
    have r : Blocked M e P y i:=fun c => off y hy c.symm
    exact no (inc (common p3 l r) (by omega))
  obtain ⟨r,hr,ok⟩:=toV
  let D:=action M e c k
  let A : DFA (Letter α k) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(i,j),Set.univ⟩
  have forms (w : List (Letter α k)) : A.evalFrom (i,j) w=(D.evalFrom i w,D.evalFrom j w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih];rfl
  obtain ⟨v,_,vi,vj⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 i hi j hj i hi r hr
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit A (i,j) K
    ⟨v,by rw [forms,vi,vj];exact fun bad => (mem_filter.mp bad).2 ok⟩
  rw [forms] at out
  exact out (mem_filter.mpr ⟨mem_product.mpr ⟨cellWord cu i hi w,cellWord cv j hj w⟩,
    pushHard entry cost (wl.trans kc) ed⟩)

end LongReturns.Window57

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
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit D r (V.erase z)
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

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
set_option maxHeartbeats 1900000 in
theorem threeSix (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (v : List α) (x y : I)
    (hit : ret M e c v x=ret M e c v y) (st : Invar M e c k ({x,y}:Finset I))
    (A C : Finset I) (ca : Cell M e c k A) (cc : Cell M e c k C)
    (cover : ∀ i,i∈A ∨ i∈C ∨ i∈({x,y}:Finset I)) (sa : A.card=3) (sc : C.card=6)
    (D : ℕ) (p4 : PairIn M 4 D) (T : ℕ) (cost : D+v.length+1+2*(k+1)≤T)
    (high : ∃ i∈A,∃ j∈({x,y}:Finset I),Blocked M e T i j) :
    PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q) := by
  let B:=({x,y}:Finset I)
  let E:=D+v.length+1+5*(k+1)
  have spokes:=collapseEdge entry hit st ca (P:=D) (by rw [sa];exact cost) high
  have price : Cheap M E (e x) (e y) :=
    pushReturn entry v (P:=0) (by omega) (by rw [hit];exact Cheap.refl _ _ _)
  have cheap : Clique M e E B := by
    intro i hi j hj
    simp only [B,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact price
    · exact price.symm
    · exact Cheap.refl _ _ _
  apply tripleCount M hs reach a e c onto entry E B (by simp [B]) cheap
  by_cases cross : ∃ i∈C,∃ j∈B,Blocked M e E i j
  · have more:=collapseEdge entry hit st cc (P:=D) (T:=E) (by rw [sc]) cross
    left
    intro g hard
    by_contra! none
    apply noTriple entry v p4 (show D+v.length+1≤E by omega) g (ret M e c v x) _ hard
    intro i
    rcases cover (g i) with s | t | u
    · exact spokes _ s
    · exact more _ t
    · exact (none i u).elim
  have clique : Clique M e E A := by
    let b : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sa])).symm
    let g (i : Fin 3) := (b i).val
    have no:=noTriple entry v p4 le_rfl g (ret M e c v x) (fun i => spokes _ (b i).property)
    unfold Blocked at no
    push Not at no
    obtain ⟨i,j,ne,h⟩:=no
    exact tripleEdge entry perm ca sa (b i).property (b j).property
      (fun eq => ne (b.injective (Subtype.ext eq))) h (by omega)
  right
  intro g hard i hi
  have rest (j : Fin 3) (ne : j≠i) : g j∈A := by
    rcases cover (g j) with s|t|u
    · exact s
    · exact (cross ⟨_,t,_,hi,hard j i ne⟩).elim
    · exact (hard j i ne (cheap _ u _ hi)).elim
  obtain ⟨j,m,jm⟩:=show ∃ j : Fin 3,∃ m : Fin 3,j≠i ∧ m≠i ∧ j≠m from by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  exact hard j m jm.2.2 (clique _ (rest j jm.1) _ (rest m jm.2.1))

theorem twoOrbits (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (v : List α) (vd : v.length+1≤2*(k+1)) (x y : I) (ne : x≠y)
    (hit : ret M e c v x=ret M e c v y) (st : Invar M e c k ({x,y}:Finset I))
    (A C : Finset I) (ca : Cell M e c k A) (cc : Cell M e c k C)
    (cover : ∀ i,i∈A ∨ i∈C ∨ i∈({x,y}:Finset I)) (size : A.card+C.card=9)
    (P D : ℕ) (p3 : PairIn M 3 P) (p4 : PairIn M 4 D) (le : D≤P) :
    PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q) ∨
    PairIn M 2 (P+10*(k+1)+Fintype.card Q) := by
  by_cases early : PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q)
  · exact .inl early
  right
  apply twoTail M hs reach a e c onto entry k perm v vd x y ne hit st A C ca cc cover size
    P p3 _ le_rfl
  intro U V sides us vs high _ _
  exfalso
  apply early
  rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact threeSix M hs reach a e c onto entry k perm v x y hit st U V ca cc cover
      us vs D p4 _ (by omega) high
  · exact threeSix M hs reach a e c onto entry k perm v x y hit st U V cc ca
      (fun i => by have := cover i;tauto) us vs D p4 _ (by omega) high

end LongReturns.Window57

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
theorem forwardSplit (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (einj : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (O Z : Finset I) (znon : Z.Nonempty) (inc : Z⊂O) (proper : O≠univ)
    (big : Invar M e c l O)
    (forward : ∀ w : List α,w.length≤k → ∀ x∈O,ret M e c w x∈O) (small : Invar M e c l Z)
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
    have h := forward (v++w) (by simp;omega) i hi
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega

theorem exposeFast (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h : ℕ) (lk : l≤k) (kh : k≤h) (money : Fintype.card Q<h+k+l+Fintype.card I)
    (lo : 3≤Fintype.card I)
    (fy : ∀ w : List α,w.length≤l → ret M e c w y=y)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤h →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    ∃ w : List α,w.length≤h ∧ X.image (ret M e c w)=univ.erase y := by
  by_contra! no
  have same (w : List α) (wl : w.length≤h) : X.image (ret M e c w)=univ.erase x := by
    obtain ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I := by rwa [card_image_iff.mpr wi]
    exact (omits xy _ hit _ sz ok).resolve_right (no w wl)
  have fixed (w : List α) (wl : w.length≤k) : ret M e c w x=x := by
    have t:=same w (wl.trans kh)
    have inj:=perm w wl
    rw [hole,image_erase inj,image_univ_of_surjective (Finite.surjective_of_injective inj)] at t
    by_contra ne
    have bad : ret M e c w x∈univ.erase x:=mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [←t] at bad
    exact notMem_erase _ _ bad
  have ei : Function.Injective e := fun _ _ h' => perm [] (by simp) (congrArg c h')
  have singleton (i : I) (f : ∀ w : List α,w.length≤l → ret M e c w i=i) :
      Invar M e c l {i} := by
    intro w wl j
    simp only [mem_singleton]
    exact ⟨fun eq => perm _ (wl.trans lk) (eq.trans (f _ wl).symm),fun eq => eq ▸ f w wl⟩
  have big : Invar M e c l X := by
    intro w wl i
    rw [hole]
    simp only [mem_erase,mem_univ,and_true]
    exact not_congr (by simpa only [mem_singleton] using singleton x (fun s sl => fixed _ (sl.trans lk)) w wl i)
  have forward (w : List α) (wl : w.length≤h) (i : I) (hi : i∈X) : ret M e c w i∈X := by
    have p:=mem_image_of_mem (ret M e c w) hi
    rw [same _ wl,←hole] at p
    exact p
  have sub : ({y} : Finset I) ⊂ X := by
    refine ⟨singleton_subset_iff.mpr ?_,?_⟩
    · rw [hole]
      exact mem_erase.mpr ⟨xy.symm,mem_univ _⟩
    · intro s
      have := card_le_card s
      rw [card_singleton] at this
      omega
  have np : X≠univ:=by intro eq; rw [eq,card_univ] at xc;omega
  have prop : (pool c X)ᶜ≠univ:=by
    obtain ⟨q,cq⟩:=onto y
    intro eq
    apply mem_compl.mp (show q∈(pool c X)ᶜ from eq ▸ mem_univ _)
    exact mem_filter.mpr ⟨mem_univ _,by rw [cq];exact sub.1 (mem_singleton_self y)⟩
  have one:=short_ball M reach {e x} (pool c X)ᶜ (singleton_nonempty _) prop k (by
    intro q hq w wl
    rw [mem_singleton.mp hq]
    apply mem_compl.mpr
    intro bad
    have h' : ret M e c w x∈X:=(mem_filter.mp bad).2
    rw [fixed w wl,hole] at h'
    exact notMem_erase _ _ h')
  rw [card_singleton,card_compl] at one
  exact forwardSplit M reach e c ei onto l h (lk.trans kh) X {y}
    (singleton_nonempty _) sub np big forward (singleton y fy) (by omega)
end LongReturns.Row56

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type}

theorem oneCell (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (st : Invar M e c k {x,y})
    (cell : Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    Two M e c k k ∨ ∀ u : List α,u.length≤k → ret M e c u x=x := by
  by_cases fx : ∀ u : List α,u.length≤k → ret M e c u x=x
  · exact .inr fx
  push Not at fx
  obtain ⟨u,ul,move⟩:=fx
  have right : ret M e c u x=y:=by
    have h:=(st u ul x).mpr (mem_insert_self _ _)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
  have left : ret M e c u y=x:=by
    have h:=(st u ul y).mpr (by simp)
    exact (mem_insert.mp h).resolve_right (fun t => ne (perm _ ul (right.trans (mem_singleton.mp t).symm)))
  let B : Finset (Fin 11):={x,y}
  let D:=action M e c k
  have path (i j : Fin 11) (same : i∈B ↔ j∈B) :
      ∃ w : List (Letter α k),D.evalFrom i w=j := by
    by_cases h : i∈B
    · have t:=same.mp h
      simp only [B,mem_insert,mem_singleton] at h t
      rcases h with rfl|rfl <;> rcases t with rfl|rfl
      · exact ⟨[],rfl⟩
      · exact ⟨[⟨u,ul⟩],right⟩
      · exact ⟨[⟨u,ul⟩],left⟩
      · exact ⟨[],rfl⟩
    exact cell.2.2.2 i (mem_compl.mpr h) j (mem_compl.mpr (fun t => h (same.mpr t)))
  have closed (U : Finset (Fin 11)) (s : WeightedBallGrowth.Stable D (fun g => g.val.length≤k) U)
      (i j : Fin 11) (hi : i∈U) (hj : j∉U) : ¬(i∈B ↔ j∈B) := by
    intro eq
    obtain ⟨w,rfl⟩:=path i j eq
    apply hj
    clear hj eq
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact s _ ih g g.property
  left
  intro X Y xn sub yp sx sy
  obtain ⟨i,hi⟩:=xn
  obtain ⟨j,hj,nj⟩:=not_subset.mp sub.2
  obtain ⟨t,nt⟩ : ∃ t,t∉Y:=by by_contra! h;exact yp (eq_univ_of_forall h)
  have a:=closed X sx i j hi nj
  have b:=closed Y sy i t (sub.1 hi) nt
  have z:=closed Y sy j t hj nt
  tauto

end LongReturns.Window55

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
theorem closedPrice (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bot : 1≤v.length) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (h : ℕ) (le : h≤6)
    (ten : h=0 ∨ PairIn M 10 (v.length+Fintype.card Q-7-h))
    (k : ℕ) (kd : k+1≤v.length) (vd : v.length+1≤2*(k+1))
    (route : (¬Trans M e c k ∧ Two M e c k k) ∨
      (Invar M e c k ({x,y}:Finset (Fin 11)) ∧
      (¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+265+18*h≤30*v.length+10*(k+1)+65*Fintype.card Q := by
  have pos : 1≤v.length:=by omega
  let n:=Fintype.card Q
  let d:=v.length
  have lo : k<v.length:=by omega
  let u10:=a::(v++[a])
  have l10 : u10.length=d+2 := by simp [u10,d]
  have r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10 := by
    let X := univ.image (ret M e c v)
    have low : X.card≤10 := by
      have up := X.card_le_univ
      by_contra! fail
      have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
        change X.card=_
        rw [card_univ,Fintype.card_fin]
        rw [Fintype.card_fin] at up
        omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q u10) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show u10=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p10 : PairIn M 10 (d+n-7-h) := by
    rcases ten with zero|p
    · subst h
      apply SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10)
      omega
    exact p
  obtain ⟨u9,l9,r9⟩:=Prices56.advance M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14-1*h) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=Prices56.advance M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19-1*h) :=
    SplitWindow.relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=Prices56.advance M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22-1*h) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=Prices56.advance M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23-1*h) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=Prices56.advance M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22-1*h) :=
    SplitWindow.relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=Prices56.advance M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (4*d+9*n-28-2*h) :=
    SplitWindow.relax (twoWords M hs 4 (by decide) (by omega) u9 [a] r9 rank _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨u3,l3,r3⟩:=Prices56.advance M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (9*d+17*n-66-5*h) :=
    SplitWindow.relax (threeExtra M hs 3 (by decide) (by omega) u7 u10 r7 r10 _ p4) (by omega)
  have good (w : List α) (sz : w.length≤k) := earlier w (sz.trans_lt lo)
  have head : u3.length+133+8*h≤12*d+30*n := by
    clear * - size n d h le l10 l9 l8 l7 l6 l5 l4 l3 bot depth
    omega
  have joint : ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j+265+18*h≤30*d+10*(k+1)+65*n := by
    have viaTwo (nt : ¬Trans M e c k) (two : Two M e c k k) :
        ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j+265+18*h≤30*d+10*(k+1)+65*n := by
      obtain ⟨i,j,pi,pj,bound⟩:=lastPrices M hs reach a e c ei onto entry k good nt two
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9
        (by clear * - size n d h le bot depth k kd vd;omega)
        (by clear * - size n d h le bot depth k kd vd l10;omega)
      refine ⟨_,_,pi,pj,?_⟩
      clear * - head bound size n d h le bot depth k kd vd
      omega
    rcases route with ⟨nt,two⟩|⟨st,via⟩
    · exact viaTwo nt two
    by_cases cell : Cell M e c k ({x,y} : Finset (Fin 11))ᶜ
    · rcases oneCell M e c k good x y ne st cell with two|fix
      · have nt : ¬Trans M e c k := by
          intro tr
          obtain ⟨i,hi⟩:=cell.1
          obtain ⟨w,hw⟩:=tr i x
          exact mem_compl.mp (show x∈({x,y} : Finset (Fin 11))ᶜ from
            hw ▸ cellWord cell i hi w) (by simp)
        exact viaTwo nt two
      have cheap : Cheap M (9*d+17*n-66-5*h) (e x) (e y) :=
        pushReturn entry v (P:=0) (by omega) (by rw [hit];exact Cheap.refl _ _ _)
      refine ⟨_,_,p3,starPair M hs reach a e c onto entry k x y ne fix cell _ p3 cheap,?_⟩
      clear * - head size n d h le bot depth k kd vd
      omega
    obtain ⟨A,C,ca,cc,sum,_,union⟩:=via cell
    have cover (i : Fin 11) : i∈A ∨ i∈C ∨ i∈({x,y} : Finset (Fin 11)) := by
      by_cases ii : i∈({x,y} : Finset (Fin 11))
      · exact .inr (.inr ii)
      have h : i∈A∪C:=by rw [union];exact mem_compl.mpr ii
      exact (mem_union.mp h).imp_right Or.inl
    rcases twoOrbits M hs reach a e c onto entry k good v vd x y ne hit st
      A C ca cc cover sum _ _ p3 p4 (by omega) with triple | pair
    · have c3:=fourPaint M _ triple
      have c5:=globalStep M 4 _ _ (by decide) c3 p5
      have c7:=Palette55.step M hs [a] 7 11 (by decide) (by decide) rank
        (Prices56.shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
      have c9:=Palette55.step M hs [a] 9 11 (by decide) (by decide) rank
        (Prices56.shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
      have price:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
      refine ⟨_,_,triple,price,?_⟩
      clear * - head size n d h le bot depth k kd vd l10
      simp only [List.length_singleton]
      omega
    refine ⟨_,_,p3,pair,?_⟩
    clear * - head size n d h le bot depth k kd vd
    omega
  obtain ⟨i,j,pi,pj,bound⟩:=joint
  obtain ⟨u2,l2,r2⟩:=Prices56.advance M 3 _ pi u3 r3
  obtain ⟨w,wl,hw⟩:=Prices56.advance M 2 _ pj u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Window57

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem trackFirst (M : DFA α Q) (e : I→Q) (c : Q→I) (v : List α)
    (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : I) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I)) :
    ret M e c u z∈({x,y} : Finset I) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

private theorem firstMove (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (hl : 2*k+1≤L)
    (money : Fintype.card Q+2<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fy : ∀ w : List α,w.length≤0 → ret M e c w y=y)
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    Invar M e c k {x,y} := by
  let B : Finset I:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackFirst M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackFirst M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  have second (u : List α) (ul : u.length≤k) : ret M e c u y∈B := by
    classical
    by_contra outside
    have stable (s : List α) (sl : s.length≤k) : ret M e c s x=x := by
      rcases mem_insert.mp (first s sl) with eq|eq
      · exact eq
      have hy : X.image (ret M e c s)=univ.erase y := by
        rw [hole,image_erase (perm s sl),
          image_univ_of_surjective (Finite.surjective_of_injective (perm s sl)),mem_singleton.mp eq]
      exact (outside (after s hy u ul (by omega))).elim
    have moves : ∃ j : ℕ,∃ s : List α,s.length=j ∧ ret M e c s y≠y :=
      ⟨_,u,rfl,fun eq => outside (by rw [eq];simp [B])⟩
    let j:=Nat.find moves
    have jk : j≤k := le_trans (Nat.find_min' moves (m:=u.length)
      ⟨u,rfl,fun eq => outside (by rw [eq];simp [B])⟩) ul
    obtain ⟨s,sj,move⟩:=Nat.find_spec moves
    change s.length=j at sj
    have pos : 0<j:=by
      by_contra! zero
      exact move (fy s (by omega))
    have fixed (t : List α) (tl : t.length≤j-1) : ret M e c t y=y := by
      by_contra ne
      have low : j≤t.length:=Nat.find_min' moves ⟨t,rfl,ne⟩
      omega
    obtain ⟨w,wl,wy⟩:=exposeFast M reach e c onto v x y xy hit k (j-1) (L-j-1)
      (by omega) (by omega) (by omega) lo fixed perm X xc hole (fun t tl => avoid t (by omega))
    rcases mem_insert.mp (after w wy s (by omega) (by omega)) with eq|eq
    · exact xy (perm s (by omega) ((stable s (by omega)).trans eq.symm))
    exact move (mem_singleton.mp eq)
  apply OrbitWindow.reflect M e c k k le_rfl perm B
  intro i hi u hu
  rcases mem_insert.mp hi with rfl|j
  · exact first u.val hu
  rw [mem_singleton.mp j]
  exact second u.val u.property

theorem dynamicPair (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (hl : 2*k+1≤L)
    (money : Fintype.card Q+2<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fixed : ∀ w : List α,w.length≤0 → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I) := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  rcases omits xy _ hit X xc inj with hole|hole
  · exact firstMove M reach a e c onto entry lo v x y xy hit k L hl money perm
      (fun w wl => (fixed w wl).2) X xc hole avoid
  rw [show ({x,y} : Finset I)={y,x} from pair_comm _ _]
  exact firstMove M reach a e c onto entry lo v y x xy.symm hit.symm k L hl money perm
    (fun w wl => (fixed w wl).1) X xc hole avoid

end LongReturns.Row56

namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem nineCosts (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (q : ℕ) (p9 : PairIn M 9 q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+130≤28*b.length+8*u10.length+6*u9.length+41*Fintype.card Q+13*q := by
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Prices56

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem pairCellsOfPrice (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ)
    (price : Fintype.card Q+2<11+3*k+(pool c {x,y}).card) :
    ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  change Fintype.card Q+2<11+3*k+(pool c B).card at price
  have cap : (pool c S).card < S.card+3*k := by
    have eq : pool c S=(pool c B)ᶜ := by ext q;simp [pool,S]
    rw [eq,card_compl]
    omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]
  have miss : ¬∀ i∈S,∀ j∈S,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j :=
    fun all => no ⟨sn,sp,si,all⟩
  push Not at miss
  obtain ⟨i,hi,j,hj,miss⟩:=miss
  let D:=action M e c k
  let A:=univ.filter (fun t => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have ai : i∈A:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have aj : j∉A:=by
    intro h
    obtain ⟨w,eq⟩:=(mem_filter.mp h).2
    exact miss w eq
  have asub : A⊆S := by
    intro t ht
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    clear ht
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (si g.val g.property _).mpr ih
  have ast : Invar M e c k A := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro t ht g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  let C:=S\A
  have cst : Invar M e c k C:=by
    intro u ul t
    simp only [C,mem_sdiff,si u ul t,ast u ul t]
  have an : A.Nonempty:=⟨i,ai⟩
  have cn : C.Nonempty:=⟨j,mem_sdiff.mpr ⟨hj,aj⟩⟩
  have ap : A≠univ:=fun eq => aj (eq ▸ mem_univ _)
  have cp : C≠univ:=fun eq => (mem_sdiff.mp (show i∈C from eq ▸ mem_univ _)).2 ai
  have lab : A.card+C.card=S.card :=
    (Nat.add_comm _ _).trans (by rw [show C=S\A from rfl,card_sdiff_of_subset asub,Nat.sub_add_cancel (card_le_card asub)])
  have pools : (pool c A).card+(pool c C).card=(pool c S).card := by
    have pc : pool c C=pool c S\pool c A:=by ext q;simp [pool,C]
    have ps : pool c A⊆pool c S := fun q h =>
      mem_filter.mpr ⟨mem_univ _,asub (mem_filter.mp h).2⟩
    rw [Nat.add_comm,pc,card_sdiff_of_subset ps,Nat.sub_add_cancel (card_le_card ps)]
  have pa:=grow M reach e c ei onto A an ap k ast
  have pc:=grow M reach e c ei onto C cn cp k cst
  refine ⟨A,C,⟨an,ap,ast,tightOrbit M reach e c ei onto k k le_rfl perm A ap ast (by omega)⟩,
    ⟨cn,cp,cst,tightOrbit M reach e c ei onto k k le_rfl perm C cp cst (by omega)⟩,
    lab.trans sc,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),?_⟩
  exact union_sdiff_of_subset asub
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem wideCells (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k m : ℕ) (lk : l≤k) (mk : m≤k) (size : Fintype.card Q<11+3*m+k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ) :
    ∃ A C : Finset (Fin 11), Cell M e c m A ∧ Cell M e c m C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ := by
  classical
  let B : Finset (Fin 11):={x,y}
  have bc : B.card=2:=card_pair ne
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sub : ({x} : Finset (Fin 11))⊂B := by
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    intro h
    have b:=card_le_card h
    rw [bc,card_singleton] at b
    omega
  have price : B.card+k+l≤(pool c B).card := by
    by_contra! t
    exact no_split M reach e c ei onto l k lk B {x} (singleton_nonempty _) sub bp st ss t
  apply pairCellsOfPrice M reach e c ei onto m (fun u ul => perm u (ul.trans mk)) x y ne
    (fun u ul => st u (ul.trans mk)) no
  change Fintype.card Q+2<11+3*m+(pool c B).card
  omega

end LongReturns.Window55

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Fits (n d B t h m l H : ℕ) : Prop :=
  t≤6 ∧ h+3≤d ∧ l+h+2≤d ∧ l≤ m ∧ m+1≤d ∧ d+1≤2*(m+1) ∧
  30*d+10*(m+1)+65*n≤B+265+18*t ∧
  (n<11+3*m+(d-1)+l ∨
    (m≤H ∧ 2*H+1≤n-10-h ∧ n<11+3*m+l+(n-10-h-H-1) ∧
      n<11+2*m+l+2*H ∧
      46*d+60*n+26*H≤B+155+19*t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem pay (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (B t h m l H : ℕ) (fit : Fits (Fintype.card Q) v.length B t h m l H)
    (ten : PairIn M 10 (v.length+Fintype.card Q-7-t))
    (miss : ¬PairIn M 10 (v.length+Fintype.card Q-7-h)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
  obtain ⟨t4,h3,lh,lm,md,dm,close,room⟩:=fit
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  let L:=n-10-h
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+Fintype.card Q-7-h by omega]
    exact miss
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩:=bad
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit k l L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have fx (u : List α) (ul : u.length≤l) := (fixed u ul).1
  have wide:=Row56.dynamicPair M reach a e c onto entry (by decide) v x y ne hit k L
    (by omega) (by rw [Fintype.card_fin];omega) perm
    (fun u ul => fixed u (by omega)) fail
  have st : Invar M e c m ({x,y} : Finset (Fin 11)) :=
    fun u ul => wide u (by omega)
  by_cases via : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c m A ∧ Cell M e c m C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ
  · obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth
      (fun inj => ne (inj hit)) earlier x y ne hit t t4 (.inr ten) m md dm (.inr ⟨st,via⟩)
    exact ⟨w,hw,by omega⟩
  rcases room with small|⟨mh,hl,cap,smaller,payable⟩
  · exact (via (wideCells M reach e c ei onto l k m (by omega) (by omega) small perm x y ne fx wide)).elim
  have no : ¬Cell M e c m ({x,y} : Finset (Fin 11))ᶜ :=
    fun yes => via (fun neg => (neg yes).elim)
  rcases pairOrAll M reach e c ei onto l m (L-H-1) lm (by omega) cap good x y ne fx st no
      with parts|all
  · exact (via (fun _ => parts)).elim
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (L-H-1) H L (by omega) all fail
  rcases pairOrDoubleExit M reach e c ei onto l m H lm mh smaller good x y ne fx st no pres
      with parts|exit
  · exact (via (fun _ => parts)).elim
  have price:=quotient9 M a e c ei entry v x y ne hit vr H pres exit _ ten
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 2200000 in
theorem bottom74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (hi : v.length≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  let d:=v.length
  let k:=d-1
  let L:=if d=7 then 63 else if d=8 then 61 else 60
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have ten : PairIn M 10 (d+67) := by
    apply SplitWindow.relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have easy (C : ℕ) (cost : 14*d+19*C≤1498) (p : PairIn M 10 C) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases first : d≤6
  · exact easy _ (by omega) ten
  have rows : (k=6 ∧ L=63) ∨ (k=7 ∧ L=61) ∨ (k=8 ∧ L=60) := by
    unfold L
    split
    · omega
    split <;> omega
  by_cases fail : PairIn M 10 (L+v.length+3)
  · exact easy _ (by omega) fail
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit k 3 L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have fx (u : List α) (ul : u.length≤3) := (fixed u ul).1
  have st : Invar M e c k {x,y}:=Row56.dynamicPair M reach a e c onto entry (by decide)
    v x y ne hit k L (by omega) (by rw [Fintype.card_fin];omega) perm
    (fun u ul => fixed u (by omega)) fail
  by_cases via : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ
  · obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth
      bad earlier x y ne hit 0 (by decide) (.inl rfl) k (by omega) (by omega) (.inr ⟨st,via⟩)
    exact ⟨w,hw,by omega⟩
  have no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ :=
    fun yes => via (fun neg => (neg yes).elim)
  rcases smallNine M reach a e c ei onto entry v x y ne hit k L eq rows perm st no fx fail _ ten
    with parts|price
  · exact (via (fun _ => parts)).elim
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window57

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow Window55
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private abbrev J := Fin 11

omit [Fintype Q] [DecidableEq Q] in
private theorem trackCell (M : DFA α Q) (e : J→Q) (c : Q→J) (v : List α)
    (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : J) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set J)) :
    ret M e c u z∈({x,y} : Finset J) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

private theorem fixedOrbit (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (x : J) (k h : ℕ) (kh : k≤h) (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset J) (xc : X.card+1=Fintype.card J) (hole : X=univ.erase x)
    (forward : ∀ w : List α,w.length≤h → ∀ i∈X,ret M e c w i∈X) :
    (∀ u : List α,u.length≤k → ret M e c u x=x) ∧ Cell M e c k X := by
  classical
  have ei : Function.Injective e := fun _ _ eq => perm [] (by simp) (congrArg c eq)
  have xi : Invar M e c k X := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    exact fun i hi u ul => forward u.val (ul.trans kh) i hi
  have single : Invar M e c k {x} := by
    have eq : ({x}:Finset J)=Xᶜ:=by ext i;simp [hole]
    rw [eq]
    intro u ul i
    simp only [mem_compl,xi u ul i]
  have fixed (w : List α) (wl : w.length≤k) : ret M e c w x=x :=
    mem_singleton.mp ((single w wl x).mpr (mem_singleton_self _))
  have qi : Fintype.card J=11:=Fintype.card_fin _
  have xn : X.Nonempty:=card_pos.mp (by omega)
  have xp : X≠univ:=by intro eq;rw [eq,card_univ] at xc;omega
  have sp : ({x}:Finset J)≠univ := by
    intro eq
    have ecard:=congrArg Finset.card eq
    rw [card_singleton,card_univ] at ecard
    omega
  have sg:=grow M reach e c ei onto {x} (singleton_nonempty _) sp k single
  have pc : pool c X=(pool c {x})ᶜ:=by ext q;simp [pool,hole]
  rw [card_singleton] at sg
  have cap : (pool c X).card<X.card+h+k:=by rw [pc,card_compl];omega
  refine ⟨fixed,xn,xp,xi,?_⟩
  intro i hi j hj
  let D:=action M e c k
  let Z:=univ.filter (fun t => ∃ w : List (Letter α k),D.evalFrom i w=t)
  have zi : i∈Z:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : Z⊆X := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (xi g.val g.property _).mpr ih
  have small : Invar M e c k Z := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have eq : Z=X := by
    by_contra ne
    exact forwardSplit M reach e c ei onto k h kh X Z ⟨i,zi⟩
      (ssubset_of_subset_of_ne sub ne) xp xi forward small cap
  exact (mem_filter.mp (show j∈Z by rw [eq];exact hj)).2

theorem orientedCell (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (m k h L : ℕ) (mk : m≤k) (kh : k≤h) (hl : h+m+1≤L)
    (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset J) (xc : X.card+1=Fintype.card J) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set J) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set J)) :
    Invar M e c m {x,y} ∨ ((∀ u : List α,u.length≤k → ret M e c u x=x) ∧ Cell M e c k X) := by
  let B : Finset J:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackCell M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackCell M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2

  by_cases has : ∃ w : List α,w.length≤h ∧ X.image (ret M e c w)=univ.erase y
  · obtain ⟨w,wl,wy⟩:=has
    left
    apply OrbitWindow.reflect M e c m m le_rfl (fun _ len => perm _ (len.trans mk)) B
    intro i hi u hu
    change ret M e c u.val i∈B
    rcases mem_insert.mp hi with rfl|j
    · exact first u.val (hu.trans mk)
    rw [mem_singleton.mp j]
    exact after w wy u.val (hu.trans mk) (by omega)
  right
  apply fixedOrbit M reach e c onto x k h kh money perm X xc hole
  intro w wl i hi
  obtain ⟨inj,ok⟩:=avoid w (by omega)
  have sz : (X.image (ret M e c w)).card+1=Fintype.card J := by
    rwa [card_image_iff.mpr inj]
  have same : X.image (ret M e c w)=X :=
    ((omits xy _ hit _ sz ok).resolve_right (fun wy => has ⟨w,wl,wy⟩)).trans hole.symm
  exact same ▸ mem_image_of_mem (ret M e c w) hi

omit [Fintype Q] [DecidableEq Q] in
theorem outsideCell (M : DFA α Q) (e : J→Q) (c : Q→J) (k : ℕ)
    (x : J) (X : Finset J) (hole : X=univ.erase x)
    (fixed : ∀ u : List α,u.length≤k → ret M e c u x=x)
    (cell : Cell M e c k X) :
    ¬ OrbitWindow.Trans M e c k ∧ OrbitWindow.Two M e c k k := by
  let D:=action M e c k
  have path (i j : J) (same : i∈X ↔ j∈X) :
      ∃ w : List (Letter α k),D.evalFrom i w=j := by
    by_cases h : i∈X
    · exact cell.2.2.2 _ h _ (same.mp h)
    have n : j∉X:=fun t => h (same.mpr t)
    simp only [hole,mem_erase,mem_univ,and_true,not_not] at h n
    exact ⟨[],h.trans n.symm⟩
  have closed (U : Finset (Fin 11)) (s : WeightedBallGrowth.Stable D (fun g => g.val.length≤k) U)
      (i j : J) (hi : i∈U) (hj : j∉U) : ¬(i∈X ↔ j∈X) := by
    intro eq
    obtain ⟨w,rfl⟩:=path i j eq
    apply hj
    clear hj eq
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact s _ ih g g.property

  constructor
  · intro trans
    obtain ⟨j,hj⟩:=cell.1
    exact closed {x} (fun i hi u hu => by
      rw [mem_singleton.mp hi]
      exact mem_singleton.mpr (fixed u.val hu))
      x j (mem_singleton_self _) (by rw [hole] at hj;exact fun e => (mem_erase.mp hj).1 (mem_singleton.mp e))
      (by
        obtain ⟨w,eq⟩:=trans x j
        rw [←eq]
        clear eq hj
        induction w using List.reverseRecOn with
        | nil => exact Iff.rfl
        | append_singleton w g ih =>
          rw [DFA.evalFrom_of_append]
          exact ih.trans (cell.2.2.1 g.val g.property _).symm)
  intro U Y xn sub yp sx sy
  obtain ⟨i,hi⟩:=xn
  obtain ⟨j,hj,nj⟩:=not_subset.mp sub.2
  obtain ⟨t,nt⟩ : ∃ t,t∉Y:=by by_contra! h;exact yp (eq_univ_of_forall h)
  have a:=closed U sx i j hi nj
  have b:=closed Y sy i t (sub.1 hi) nt
  have z:=closed Y sy j t hj nt
  tauto

theorem switchOrCell (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (m k h L : ℕ) (mk : m≤k) (kh : k≤h) (hl : h+m+1≤L)
    (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    Invar M e c m {x,y} ∨ (¬ OrbitWindow.Trans M e c k ∧ OrbitWindow.Two M e c k k) := by
  have qi : Fintype.card J=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card J-1) (L+v.length+3):=by rw [qi];exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  rcases omits xy _ hit X xc inj with hole|hole
  · exact (orientedCell M reach a e c onto entry v x y xy hit m k h L mk kh hl money perm X xc hole avoid).imp_right
      (fun p => outsideCell M e c k x X hole p.1 p.2)
  rw [show ({x,y}:Finset J)={y,x} from pair_comm _ _]
  exact (orientedCell M reach a e c onto entry v y x xy.symm hit.symm m k h L mk kh hl money perm X xc hole avoid).imp_right
    (fun p => outsideCell M e c k y X hole p.1 p.2)

end LongReturns.Row56

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem switchPrice75 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : Fintype.card Q≤75) (lo : 18≤v.length)
    (ten : PairIn M 10 (v.length+Fintype.card Q-7-4))
    (miss : ¬PairIn M 10 (v.length+Fintype.card Q-7-(2*v.length-20))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401) := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  let L:=n-10-(2*d-20)
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+Fintype.card Q-7-(2*v.length-20) by omega]
    exact miss
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit 17 k (L-18) L
    (by omega) (by omega) (by omega) (by omega) perm fail with st|two
  · let B : Finset (Fin 11):={x,y}
    have bc : B.card=2:=card_pair ne
    have bp : B≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
    have price:=(SplitWindow.growBall M reach e c ei onto 17 B
      (card_pos.mp (by omega)) bp st).trans (card_le_card (SplitWindow.ballInside M e c 17 st))
    have pen : n+2<11+3*17+(SplitWindow.pool c {x,y}).card := by
      change n+2<11+3*17+(SplitWindow.pool c B).card
      omega
    have via:=fun no => pairCellsOfPrice M reach e c ei onto 17
      (fun u ul => perm u (by omega)) x y ne st no pen
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 4 (by decide) (.inr ten) 17 (by omega) (by omega) (.inr ⟨st,via⟩)
    exact ⟨w,hw,by split <;> omega⟩
  obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 4 (by decide) (.inr ten) k (by omega) (by omega) (.inl two)
  exact ⟨w,hw,by split <;> omega⟩

end LongReturns.Window57

namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem risePairAt (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3 ≤ Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (j m k L : ℕ) (jm : j ≤ m) (mk : m ≤ k) (hl : j+m+1 ≤ L)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c j {x,y})
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    (∀ u : List α,u.length ≤ j → ret M e c u x=x) ∨ Invar M e c m {x,y} := by
  by_cases fx : ∀ u : List α,u.length ≤ j → ret M e c u x=x
  · exact Or.inl fx
  right
  push Not at fx
  obtain ⟨w,wl,move⟩:=fx
  have wi:=perm w (wl.trans (jm.trans mk))
  have right : ret M e c w x=y := by
    have h:=(st w wl x).mpr (mem_insert_self _ _)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
  have left : ret M e c w y=x := by
    have h:=(st w wl y).mpr (by simp)
    exact (mem_insert.mp h).resolve_right (fun t => xy (wi (right.trans (mem_singleton.mp t).symm)))
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have swap (i : I) : (univ.erase i).image (ret M e c w)=univ.erase (ret M e c w i) := by
      rw [image_erase wi,image_univ_of_surjective (Finite.surjective_of_injective wi)]
    rcases omits xy _ hit X xc inj with init|init
    · rcases mem_insert.mp hz with h|h
      · exact Or.inl (by rw [h,init])
      exact Or.inr (by rw [mem_singleton.mp h,init,swap,right])
    rcases mem_insert.mp hz with h|h
    · exact Or.inr (by rw [h,init,swap,left])
    exact Or.inl (by rw [mem_singleton.mp h,init])
  apply OrbitWindow.reflect M e c m m le_rfl (fun _ ul => perm _ (ul.trans mk))
  intro z hz g gl
  let u:=g.val
  have ul : u.length ≤ m:=gl
  have ui:=perm u (ul.trans mk)
  have ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I) := by
    rcases both z hz with init|dest
    · rw [←init]
      exact (avoid u (by omega)).2
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  change ret M e c u z∈({x,y}:Finset I)
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

theorem risePair (M : DFA α Q) (a : α) (e : Fin 11→Q) (c : Q→Fin 11)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : Fin 11) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (kk : 16 ≤ k) (hl : 30 ≤ L)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c 13 {x,y})
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (∀ u : List α,u.length ≤ 13 → ret M e c u x=x) ∨ Invar M e c 16 {x,y} := by
  exact risePairAt M a e c entry (by rw [Fintype.card_fin];decide)
    v x y xy hit 13 16 k L (by decide) kk hl perm st (by rw [Fintype.card_fin];exact fail)

end LongReturns.Row56

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

def LargePlan (d t h m H : ℕ) : Prop :=
  13≤d ∧ 12≤ m ∧ m≤d-1 ∧ m≤13 ∧ h+m+1+(d-1)≤64 ∧ h+m<2*(d-1) ∧
  4≤t ∧ t≤10 ∧ 40*d≤784+18*min t 6 ∧
  ((m=13 ∧ 17≤d) ∨
    (m≤H ∧ 2*H+1≤64-h ∧ 74<11+3*m+(64-h-H-1) ∧ 74<11+2*m+2*H ∧
      46*d+26*H≤1044+19*t))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem large74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (t h m H : ℕ) (plan : LargePlan v.length t h m H)
    (ten : PairIn M 10 (v.length+67-t))
    (miss : ¬PairIn M 10 (v.length+67-h)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  obtain ⟨lo,bm,md,mt,budget,volume,tl,th,close,cases'⟩:=plan
  let d:=v.length
  let k:=d-1
  let L:=64-h
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+67-h by omega]
    exact miss
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  let B:Finset (Fin 11):={x,y}
  let Via (s : ℕ):= ¬Cell M e c s Bᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c s A ∧ Cell M e c s C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=Bᶜ
  have last (s : ℕ) (lb : 12≤ s) (ub : s≤k)
      (route : (¬Trans M e c s ∧ Two M e c s s) ∨ (Invar M e c s B ∧ Via s)) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit (min t 6) (by omega) (.inr (SplitWindow.relax ten (by omega)))
      s (by omega) (by omega) route
    exact ⟨w,hw,by omega⟩
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    md (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact last k (by omega) le_rfl (.inl two)
  by_cases via : Via m
  · exact last m bm md (.inr ⟨st,via⟩)
  have no : ¬Cell M e c m Bᶜ := fun yes => via (fun neg => (neg yes).elim)
  rcases cases' with ⟨rfl,big⟩|⟨mh,hl,cap,smaller,payable⟩
  · rcases Row56.risePair M a e c entry v x y ne hit k L (by omega) (by omega)
        perm st fail with fx|rise
    · exact (via (pairCells M reach e c ei onto 13 13 le_rfl (by omega)
        good x y ne fx st)).elim
    have bc : B.card=2:=card_pair ne
    have bp : B≠univ:=by intro he;rw [he,card_univ,Fintype.card_fin] at bc;omega
    have price:=(SplitWindow.growBall M reach e c ei onto 16 B
      (card_pos.mp (by omega)) bp rise).trans (card_le_card (SplitWindow.ballInside M e c 16 rise))
    have pen : Fintype.card Q+2<11+3*16+(SplitWindow.pool c {x,y}).card := by
      change Fintype.card Q+2<11+3*16+(SplitWindow.pool c B).card
      omega
    exact last 16 (by decide) (by omega) (.inr ⟨rise,fun out =>
      pairCellsOfPrice M reach e c ei onto 16 (fun u ul => perm u (by omega))
        x y ne rise out pen⟩)
  rcases freeLower M reach e c ei onto m good x y ne st no with parts|mass
  · exact (via (fun _ => parts)).elim
  have exit (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) :
      ∃ i∈U,∃ u : List α,u.length≤L-H-1 ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ctr:=cutCapacity M reach e c onto m (L-H-1) (by omega) good U un up stuck
    omega
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (L-H-1) H L (by omega) exit fail
  have out (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ui : Invar M e c H U := fun w wl =>
      reflectHoles _ x y ne (pres w wl) U same (fun i hi => stuck i hi w wl)
    have ctr:=doubleCutCapacity M reach e c onto m H mh U un up ui
    omega
  have price:=quotient9 M a e c ei entry v x y ne hit vr H pres out _ ten
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem table74 (d : ℕ) (P : ℕ → Prop) (bot : 10≤d) (top : d≤22)
    (base : P 0)
    (easy : ∀ h : ℕ, h≤28 → 33*d≤225+19*h → ¬ P h)
    (pay : ∀ t h m l H : ℕ, P t → Fits 74 d 5329 t h m l H → P h)
    (large : ∀ t h m H : ℕ,P t → LargePlan d t h m H → P h) : False := by
  by_cases small : d≤16
  · interval_cases d
    · have p6:=pay 0 6 9 2 22 base (by unfold Fits;decide)
      exact easy 6 (by decide) (by decide) p6
    · have p2:=pay 0 2 10 7 19 base (by unfold Fits;decide)
      have p8:=pay 2 8 10 1 22 p2 (by unfold Fits;decide)
      exact easy 8 (by decide) (by decide) p8
    · have p3:=pay 0 3 11 7 18 base (by unfold Fits;decide)
      have p9:=pay 3 9 11 1 21 p3 (by unfold Fits;decide)
      exact easy 9 (by decide) (by decide) p9
    · have p4:=pay 0 4 12 7 17 base (by unfold Fits;decide)
      exact easy 11 (by decide) (by decide) (large 4 11 12 20 p4 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 13 8 15 base (by unfold Fits;decide)
      have p7:=pay 4 7 13 5 17 p4 (by unfold Fits;decide)
      exact easy 13 (by decide) (by decide) (large 7 13 12 20 p7 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 14 9 14 base (by unfold Fits;decide)
      have p9:=pay 4 9 14 4 16 p4 (by unfold Fits;decide)
      exact easy 15 (by decide) (by decide) (large 9 15 12 20 p9 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 15 10 15 base (by unfold Fits;decide)
      have p10:=pay 4 10 15 4 15 p4 (by unfold Fits;decide)
      exact easy 16 (by decide) (by decide) (large 10 16 13 19 p10 (by unfold LargePlan;decide))
  have four : P 4 := by
    by_cases low : d≤19
    · exact pay 0 4 14 11 0 base
        ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    exact pay 0 4 (33-d) 11 0 base
      ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  have six:=pay 4 6 14 9 0 four
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  apply easy (2*d-16) (by omega) (by omega)
  apply large 6 _ 13 0 six
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    .inl ⟨rfl,by omega⟩⟩

set_option maxHeartbeats 1100000 in
theorem fromTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (lo : 10≤v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  let d:=v.length
  let P:=fun t : ℕ => PairIn M 10 (d+67-t)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have base : P 0 := by
    apply SplitWindow.relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  by_contra slow
  apply table74 d P lo (by omega) base
  · intro h hl cost p
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact slow ⟨w,hw,by omega⟩
  · intro t h m l H p fit
    by_contra no
    apply slow
    apply pay M hs a size reach e c ei onto entry v depth bad earlier r10 5329 t h m l H
    · rw [eq];exact fit
    · rw [show v.length+Fintype.card Q-7-t=d+67-t by omega];exact p
    · rw [show v.length+Fintype.card Q-7-h=d+67-h by omega];exact no
  intro t h m H p fit
  by_contra no
  exact slow (large74 M hs a size reach e c ei onto entry v depth bad earlier r10 eq t h m H fit p no)

end LongReturns.Window57

namespace LongReturns.Window55
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow SplitEleven Row56
open SplitWindow (inc trapped)
variable {α Q : Type} [Fintype Q]

set_option maxHeartbeats 1300000 in
theorem cheapTrap (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (k L : ℕ) (budget : 2*k+1≤L)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (chain : Two M e c k k) (fail : ¬PairIn M 10 (L+v.length+3))
    (B : ℕ) (big : v.length+1≤B) (four : PairIn M 4 B) :
    PairIn M 2 (B+17*(k+1)+Fintype.card Q) ∨ PairIn M 3 (B+Fintype.card Q) := by
  classical
  have lo : 3≤Fintype.card I:=by decide
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,xy⟩:=bad
  let F:Finset I:={x,y}
  have fc : F.card=2:=card_pair xy
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  obtain ⟨z,hz,eq⟩ : ∃ z∈F,X=univ.erase z := by
    rcases omits xy _ hit X xc inj with h|h
    · exact ⟨x,mem_insert_self _ _,h⟩
    exact ⟨y,by simp [F],h⟩
  let D:=action M e c k
  have miss (f : I→I) (fi : Function.Injective f)
      (ok : Set.InjOn (ret M e c v) ((X.image f) : Set I)) : f z∈F := by
    rw [eq,image_erase fi,image_univ_of_surjective (Finite.surjective_of_injective fi)] at ok
    by_contra no
    have ax : x≠f z := fun h => no (h ▸ mem_insert_self _ _)
    have ay : y≠f z := fun h => no (h ▸ (by simp [F]))
    exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)
  have stuck (w : List (Letter α k)) (wl : w.length≤2) : D.evalFrom z w∈F := by
    rcases w with _|⟨u,_|⟨t,_|⟨b,w⟩⟩⟩
    · exact hz
    · exact miss _ (perm u.val u.property) (avoid u.val (u.property.trans (by omega))).2
    · have comp : ret M e c (u.val++[a]++t.val)=(ret M e c t.val) ∘ (ret M e c u.val) := by
        funext i
        have step : M.evalFrom (e i) (u.val++[a])=e (ret M e c u.val i) := by
          rw [DFA.evalFrom_of_append]
          exact entry _
        change c (M.evalFrom (e i) ((u.val++[a])++t.val))=c (M.evalFrom (e (ret M e c u.val i)) t.val)
        rw [DFA.evalFrom_of_append,step]
      exact miss _ ((perm t.val t.property).comp (perm u.val u.property))
        (by rw [←comp];exact (avoid _ (by have := u.property;have := t.property;simp;omega)).2)
    · simp at wl
  obtain ⟨U,un,uf,closed⟩:=trapped D F fc z stuck
  have cl : Clique M e B U := by
    have gate (i : I) (hi : i∈U) : M.evalFrom (e i) (v++[a])=e (ret M e c v x) := by
      rw [DFA.evalFrom_of_append]
      have eq : ret M e c v i=ret M e c v x := by
        rcases mem_insert.mp (uf hi) with rfl|h
        · rfl
        rw [mem_singleton.mp h,hit]
      rw [←eq]
      exact entry _
    exact fun i hi j hj => ⟨v++[a],by simpa using big,(gate i hi).trans (gate j hj).symm⟩
  by_cases across : Cross M e B U
  · left
    have small : U.card≤2 := (card_le_card uf).trans fc.le
    have neg : Uᶜ.Nonempty := by
      rw [←card_pos,card_compl,Fintype.card_fin]
      omega
    have full:=fill M a e c entry k perm chain U un neg (fun i hi b _ => closed _ hi b) _ across
    have ub : U.card*Uᶜ.card-1≤17 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    refine pairSign M hs reach a e c onto entry _ U un U Subset.rfl
      (fun i hi j hj => inc (cl i hi j hj) (by omega)) ?_ ?_
    · simp [Clique]
    exact fun i hi j hj => inc (full i hi j hj) (Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) B)
  exact Or.inr (threeCost M hs reach a e c ei onto entry B four U un cl across)
end LongReturns.Window55

namespace LongReturns.Seven56
open Window55
open SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem riseMidTrap (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem middleTrap (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*Fintype.card Q := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=(n-11)/3+1
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 11) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤10:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 11)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 11))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤11:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)

  have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];clear * - ge;omega) good
  let L:=2*k+1
  let H:=n-11-2*k
  have route (q : ℕ) (ub : q≤H) (p10 : PairIn M 10 (d+n-7-q))
      (cases' : q=H ∨ (q=0 ∧ ¬PairIn M 10 (L+v.length+3))) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*n := by
    have p9 : PairIn M 9 (d+2*n-14-q) :=
      SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];clear * - ge ub;omega)
    obtain ⟨base9,bl,br⟩:=riseMidTrap M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=riseMidTrap M 9 _ p9 base9 br
    let Y:=2*d+n-5-q
    let Z:=3*d+3*n-19-2*q
    let P:=d+3*n-19-q
    have l9 : base9.length≤Y := by clear * - ge ub lo bound bl ul;omega
    have zl : u8.length≤Z := by clear * - ge ub lo bound l8 l9;omega
    have pbig : n≤P := by clear * - ge ub lo bound;omega
    have p8 : PairIn M 8 P := SplitWindow.relax (reuse M hs [a] 8 11 6 (by decide) (by clear * - ge;omega)
      (by decide) (by decide) (by decide) ra _ p9) (by rw [List.length_singleton];clear * - ge ub lo bound;omega)
    obtain ⟨u7,l7,r7⟩:=riseMidTrap M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u6,l6,r6⟩:=riseMidTrap M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u5,l5,r5⟩:=riseMidTrap M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      SplitWindow.relax (reuse M hs u 5 10 1 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ru _ p6) (by clear * - ge ul pbig;omega)
    obtain ⟨u4,l4,r4⟩:=riseMidTrap M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+5*n+d+Y-4) :=
      SplitWindow.relax (twoWords M hs 4 (by decide) (by clear * - ge;omega) base9 [a] br ra _ p5)
        (by rw [List.length_singleton];clear * - ge l9 pbig;omega)
    obtain ⟨u3,l3,r3⟩:=riseMidTrap M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (2*P+7*n+2*d+Z+Y-4) :=
      SplitWindow.relax (threeExtra M hs 3 (by decide) (by clear * - ge;omega) u7 u r7 ru _ p4) (by clear * - ge l7 zl ul pbig;omega)

    have pay (t s : ℕ) (h3 : PairIn M 3 t) (h2 : PairIn M 2 s)
        (ts : Z+P+(P+n-3)+(P+2*n-4)+(P+3*n+d-3)+(P+5*n+d+Y-4)+t+s+367≤76*n) :
        ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+367≤76*n := by
      obtain ⟨u2,l2,r2⟩:=riseMidTrap M 3 _ h3 u3 r3
      obtain ⟨w,wl,hw⟩:=riseMidTrap M 2 _ h2 u2 r2
      exact ⟨w,sync_of_one M hw,by clear * - ge zl l7 l6 l5 l4 l3 l2 ts wl;omega⟩
    rcases cases' with top|⟨zero,fail⟩
    · have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
          t+s≤2*(2*P+7*n+2*d+Z+Y-4)+3*(k+1)+n := by
        by_cases tr : Trans M e c k
        · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by clear * - ge bound lo top;omega⟩
        exact lastPrices M hs reach a e c ei onto entry k good tr two
          u ru (by clear * - ge;omega) _ _ _ _ _ p3 p5 p4 p7 p9
          (by clear * - ge bound lo top;omega) (by clear * - ge bound lo top ul;omega)
      obtain ⟨t,s,h3,h2,ts⟩:=prices
      exact pay t s h3 h2 (by clear * - ge bound lo top ts;omega)
    rcases cheapTrap M hs reach a e c ei onto entry v bad k L le_rfl good two fail _
      (by clear * - ge lo bound zero;omega) p4 with hit|none
    · exact pay _ _ p3 hit (by clear * - ge bound lo zero;omega)
    exact pay _ _ none (OddCycle.ten M hs (by omega) u ru _ _ _ _ none p5 p7 p9)
      (by clear * - ge bound lo zero ul;omega)
  by_cases hp : PairIn M 10 (L+v.length+3)
  · exact route H le_rfl (SplitWindow.relax hp (by clear * - ge bound lo;omega)) (Or.inl rfl)
  exact route 0 (Nat.zero_le _) (SplitWindow.relax (start M hs u 10 (by decide) (by omega) ru)
    (by clear * - ge ul;omega)) (Or.inr ⟨rfl,hp⟩)

end LongReturns.Seven56

namespace LongReturns.OrbitWindow

open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance57Late57 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
theorem late57 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 71≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+371≤74*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,rz⟩,p8⟩ := bounds M hs a 11 (by decide) e c entry onto l k lk good tr two v bad
  let X := univ.image (ret M e c v)
  have low : X.card≤11-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,_⟩ := turns M a e c entry (by simp) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (11-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin 11))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := (project _ _ lands).trans low
  have ry : (univ.image (fun q => M.evalFrom q y)).card≤9 := (project _ _ landsY).trans (by omega)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 :=
    (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)
  let d := v.length
  let n := Fintype.card Q
  let K := k+1
  let L := l+1
  let T := min (2*K+3*L) (3*K+L)
  unfold toll at p8 zl
  have p8' : PairIn M 8 (d+n+T-4) := SplitWindow.relax p8 (by omega)
  obtain ⟨z7,l7,r7⟩ := advance57Late57 M 8 _ p8' z rz
  have p7 : PairIn M 7 (d+2*n+T-7) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p8') (by rw [List.length_singleton];omega)
  obtain ⟨z6,l6,r6⟩ := advance57Late57 M 7 _ p7 z7 r7
  have p6 : PairIn M 6 (d+3*n+T-8) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨z5,l5,r5⟩ := advance57Late57 M 6 _ p6 z6 r6
  have p5 : PairIn M 5 (2*d+4*n+T-7) :=
    SplitWindow.relax (reuse M hs x 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) rx _ p6) (by omega)
  obtain ⟨z4,l4,r4⟩ := advance57Late57 M 5 _ p5 z5 r5
  let D := 4*d+K+L+T+6*n-5
  have p4 : PairIn M 4 D :=
    SplitWindow.relax (Seven56.twoWords M hs 4 (by decide) (by omega) y [a] ry r11 _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨z3,l3,r3⟩ := advance57Late57 M 4 _ p4 z4 r4
  let B := 9*d+2*K+2*L+3*T+9*n-5
  have p3 : PairIn M 3 B :=
    SplitWindow.relax (Seven56.threeExtra M hs 3 (by decide) (by omega) z7 x r7 rx _ p4) (by omega)
  have head : z3.length+27≤12*d+2*K+2*L+6*T+16*n := by omega
  have goodL (u : List α) (h : u.length≤l) := good u (h.trans lk)
  have prices : ∃ s : ℕ,PairIn M 2 s ∧ z3.length+B+s+371≤74*n := by
    by_cases connected : Trans M e c l
    · exact ⟨_,primeFinal M a e c entry v bad l (by omega) goodL connected,by omega⟩
    obtain ⟨U,pos,neg,stable⟩:=partition M e c l k connected
    have coll : ∃ i j : Fin 11,i≠j ∧ ret M e c v i=ret M e c v j := by
      by_contra! avoid
      exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
    obtain ⟨i,j,ij,hit⟩:=coll
    have ed : Cheap M (v.length+1) (e i) (e j) :=
      ⟨v++[a],by simp,by rw [gate,gate,hit]⟩
    refine ⟨n+d+9*K+29*L,?_,by omega⟩
    intro f _
    refine ⟨0,1,by decide,?_⟩
    obtain ⟨w,wl,h⟩:=twoTail M a e c entry (by decide) k good tr U pos neg l lk stable two
      _ i j ij ed (f 0) (f 1)
    have ub : U.card*Uᶜ.card-1≤29 := by
      have cc:=U.card_le_univ
      rw [card_compl,Fintype.card_fin]
      rw [Fintype.card_fin] at cc
      interval_cases hU : U.card <;> decide
    have := Nat.mul_le_mul_right (l+1) ub
    simp only [Fintype.card_fin] at wl
    exact ⟨w,by omega,h⟩
  obtain ⟨s,h2,ts⟩:=prices
  obtain ⟨z2,l2,r2⟩ := advance57Late57 M 3 _ p3 z3 r3
  obtain ⟨w,wl,hw⟩ := advance57Late57 M 2 _ h2 z2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.OrbitWindow

namespace LongReturns.Window57
open Finset SaturatedRows OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Short (N : ℕ) : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ (a : α), 64≤Fintype.card Q → Fintype.card Q≤N →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11→Q) (c : Q→Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ (v : List α), ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    v.length≤(Fintype.card Q-11)/3+1 →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+(N-Fintype.card Q)≤(N-1)^2

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
theorem linearShort (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (B : ℕ) (room : (Fintype.card Q≤76 ∧ Fintype.card Q+5549≤B) ∨
      (77≤Fintype.card Q ∧ 5776+152*(Fintype.card Q-77)≤B)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
  let n:=Fintype.card Q
  let d:=v.length
  let Goal:=∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B
  let P:=fun t : ℕ => PairIn M 10 (d+n-7-t)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have base : P 0 := by
    apply SplitWindow.relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have enough (h : ℕ) (small : 33*d+73*n≤B+298+19*h) (hl : h≤d) (p : P h) : Goal := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases done : 33*d+73*n≤B+298
  · exact enough 0 (by omega) (by omega) base
  have bottom : 12≤d := by omega
  have close (t h m l H : ℕ) (p : P t) (fit : Fits n d B t h m l H) (q : ¬P h) : Goal :=
    pay M hs a size reach e c ei onto entry v depth bad earlier r10 B t h m l H fit p q
  have usePrice (t h m l H : ℕ) (p : P t) (small : 33*d+73*n≤B+298+19*h)
      (fit : Fits n d B t h m l H) : Goal := by
    by_cases q : P h
    · exact enough h small (by have := fit.2.1;omega) q
    exact close t h m l H p fit q
  by_cases first : d≤16
  · have plan : ∃ h l H : ℕ, 33*d+73*n≤B+298+19*h ∧ Fits n d B 0 h (d-1) l H := by
      interval_cases d
      · refine ⟨2,8,25,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨3,8,23,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨5,7,22,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨7,6,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨9,5,18,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨h,l,H,small,fit⟩:=plan
    exact usePrice 0 h (d-1) l H base small fit
  by_cases four : P 4
  · by_cases edge : d=17
    · apply usePrice 4 11 16 4 0 four (by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    apply usePrice 4 (d-3) 17 1 0 four (by omega)
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  exact close 0 4 14 11 0 base
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩ four

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
theorem price75 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (hi : Fintype.card Q≤75) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401) := by
  let B:=Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401)
  have budget : (Fintype.card Q≤73 ∧ B=Fintype.card Q+5255) ∨ B=Fintype.card Q+5401 := by
    unfold B
    split <;> omega
  let n:=Fintype.card Q
  let d:=v.length
  let Goal:=∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B
  let P:=fun t : ℕ => PairIn M 10 (d+n-7-t)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have base : P 0 := by
    apply SplitWindow.relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have enough (h : ℕ) (small : 33*d+73*n≤B+298+19*h) (hl : h≤d) (p : P h) : Goal := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases done : 33*d+73*n≤B+298
  · exact enough 0 (by omega) (by omega) base
  have bottom : 10≤d := by omega
  have close (t h m l H : ℕ) (p : P t) (fit : Fits n d B t h m l H) (q : ¬P h) : Goal :=
    pay M hs a size reach e c ei onto entry v depth bad earlier r10 B t h m l H fit p q
  have usePrice (t h m l H : ℕ) (p : P t) (small : 33*d+73*n≤B+298+19*h)
      (fit : Fits n d B t h m l H) : Goal := by
    by_cases q : P h
    · exact enough h small (by have := fit.2.1;omega) q
    exact close t h m l H p fit q
  by_cases first : d≤14
  · have plan : ∃ h l H : ℕ, 33*d+73*n≤B+298+19*h ∧ Fits n d B 0 h (d-1) l H := by
      interval_cases d
      · refine ⟨2,6,21,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨4,5,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨6,4,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨7,4,19,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · by_cases lowN : Fintype.card Q≤73
        · refine ⟨9,3,17,by omega,?_⟩
          unfold Fits
          refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
          exact ⟨by omega,by omega,by omega,by omega,by omega⟩
        refine ⟨9,3,18,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨h,l,H,small,fit⟩:=plan
    exact usePrice 0 h (d-1) l H base small fit
  by_cases four : P 4
  · by_cases e15 : d=15
    · apply usePrice 4 11 14 2 18 four (by omega)
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    by_cases e16 : d=16
    · apply usePrice 4 13 15 1 17 four (by omega)
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    by_cases e17 : d=17
    · apply usePrice 4 14 16 1 0 four (by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    by_cases cut : P (2*d-20)
    · obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ cut
      simp only [List.length_cons,List.length_append,List.length_nil] at wl
      exact ⟨w,hw,by omega⟩
    exact switchPrice75 M hs a size reach e c ei onto entry v depth bad earlier hi
      (by omega) four cut
  exact close 0 4 14 9 0 base
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩ four

theorem short75 : Short 75 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  obtain ⟨w,hw,wl⟩:=price75 M hs a lo reach e c ei onto entry v depth bad earlier r10 hi
  split at wl <;> exact ⟨w,hw,by norm_num;omega⟩

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem short74 : Short 74 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  by_cases eq : Fintype.card Q=74
  · have sol : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
      by_cases first : v.length≤9
      · exact bottom74 M hs a lo reach e c ei onto entry v depth bad earlier r10 eq first
      exact fromTen M hs a lo reach e c ei onto entry v depth bad earlier r10 eq (by omega)
    obtain ⟨w,hw,wl⟩:=sol
    exact ⟨w,hw,by norm_num;omega⟩
  obtain ⟨w,hw,wl⟩:=price75 M hs a lo reach e c ei onto entry v depth bad earlier r10 (by omega)
  rw [if_pos (by omega : Fintype.card Q≤73)] at wl
  exact ⟨w,hw,by norm_num;omega⟩

end LongReturns.Window57

namespace LongReturns.Window57
open Finset CommonCore
variable {I : Type} [Fintype I] [DecidableEq I]

def StrongPush (R : ℕ→I→I→Prop) :=
  ∀ m : ℕ,∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (g : I→I) (i : I), i∈U ∧ g i∉U ∧ Function.Injective g ∧
      ∀ a b,R m (g a) (g b) → R (m+1) a b
noncomputable def touching (R : I→I→Prop) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ j,i≠j ∧ (R i j ∨ R j i))
def shortLayers (h : ℕ) := h*(h+1)/2+min h 2
end LongReturns.Window57

namespace LongReturns.Window57
open Finset CommonCore ChromaticFive
variable {α Q I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
def Fibre (M : DFA α Q) (p : Q→I) (C : ℕ) (x y : I) : Prop :=
  ∀ i j : Q,p i=x → p j=y → Cheap M C i j

def FibreShift (M : DFA α Q) (p : Q→I) (H : ℕ) : Prop :=
  ∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (u : List α) (g : I→I) (i : I),u.length≤H ∧
      (∀ q : Q,p (M.evalFrom q u)=g (p q)) ∧ i∈U ∧ g i∉U ∧ (∀ j,g j=g i → j=i)
end LongReturns.Window57

namespace LongReturns.Window57
open Finset CommonCore ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype I] [DecidableEq I]

def PermShift (M : DFA α Q) (p : Q→I) (H : ℕ) : Prop :=
  ∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (u : List α) (g : I→I) (i : I),u.length≤H ∧
      (∀ q : Q,p (M.evalFrom q u)=g (p q)) ∧ i∈U ∧ g i∉U ∧ Function.Injective g
end LongReturns.Window57

namespace LongReturns.SquareBarrier
open Finset Seven56 CommonCore

abbrev V := Fin 11

def block (i : V) : Finset V := {i,i+1,i+2}
def R (i j : V) : Prop := ¬Disjoint (block i) (block j)
def base : Finset V := {0,1,3,4,6,7,9}
def certs : Finset (Finset V) :=
  {{0,3,6},{0,3,7},{0,4,7},{1,4,7},{1,4,9},{1,6,9},{3,6,9}}
def shift (a : V) (Y : Finset V) := Y.image (fun x => a+x)
end LongReturns.SquareBarrier

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private def PieceThirdPrice (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (S : Finset (Fin 11)) := S.Nonempty ∧ S≠univ ∧ Invar M e c k S
end LongReturns.Window55

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 2800000 in
theorem component74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun x => M.step x a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Window54.cap 74 (Fintype.card Q) := by
  let n:=Fintype.card Q
  have floor : (if n<74 then 5328 else 5329+146*(n-74))≤Window54.cap 74 (Fintype.card Q) := by
    split
    · rename_i h
      rw [Window54.cap,if_pos h]
      decide
    · exact Window54.line 74 n (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (n-11)/2+1<v.length
  · by_cases big : 71≤n
    · obtain ⟨w,hw,wl⟩:=late57 M hs reach a e c entry v bad earlier (by omega) late big
      exact ⟨w,hw,by split at floor <;> omega⟩
    obtain ⟨w,hw,wl⟩:=late56Final M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  by_cases low : n<64
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs ge [a] _ rank.le small
    simp only [List.length_append,List.length_cons,List.length_nil] at wl
    exact ⟨w,hw,by split at floor <;> omega⟩
  have large : 64≤n:=by omega
  by_cases mid : (n-11)/3+1<v.length
  · obtain ⟨w,hw,wl⟩:=middleTrap M hs a large reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨w,hw,by split at floor <;> omega⟩
  have early : v.length≤(n-11)/3+1:=by omega
  by_cases last : n≤74
  · obtain ⟨w,hw,wl⟩:=short74 M hs a large last reach e c ei onto entry v bad earlier small early
    norm_num at wl
    exact ⟨w,hw,by split at floor <;> omega⟩
  by_cases next : n=75
  · obtain ⟨w,hw,wl⟩:=short75 M hs a large next.le reach e c ei onto entry v bad earlier small early
    norm_num at wl
    rw [Window54.cap,if_neg (by omega),show Fintype.card Q=75 from next]
    exact ⟨w,hw,by norm_num;omega⟩
  apply linearShort M hs a large reach e c ei onto entry v early bad earlier small
  by_cases sm : n=76
  · left
    refine ⟨sm.le,?_⟩
    rw [Window54.cap,if_neg (by omega),show Fintype.card Q=76 from sm]
    decide
  have up:=Window54.line 77 n (by decide) (by omega)
  rw [Window54.cap,if_neg (by omega)] at up
  right
  rw [Window54.cap,if_neg (by omega)]
  exact ⟨by omega,by omega⟩

theorem direct74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun x => M.step x a)).card≤11)
    (ge : 74≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  let n:=Fintype.card Q
  have floor:=Window54.line 74 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (by omega)] at floor
  refine RankSplice.assemble M hs a 11 (Fintype.card Q) rfl rank (Window54.cap 74) (fun m => 73*m-354) _
    (fun D h => component74 D h a) ?_ ?_ ?_ ?_ ?_ ?_
  · intro I inst dec D h r geI
    by_cases big : 11≤Fintype.card I
    · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong D h big [a] r
      rw [List.length_singleton] at wl
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,wl⟩:=Prices56.ten D h geI [a] r
    rw [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · rw [Window54.cap,if_neg (by omega)]
  · omega
  · intro m lt pos
    rw [Window54.cap]
    split
    · omega
    · have e : (m-1)^2 < (Fintype.card Q-1)^2 := by
        have l : m-1<Fintype.card Q-1 := by omega
        nlinarith
      omega
  · intro m lt pos
    omega
  · omega

end LongReturns.Window57

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro α Q inst dec M hs a
  exact LongReturns.Window57.direct74 M hs a
