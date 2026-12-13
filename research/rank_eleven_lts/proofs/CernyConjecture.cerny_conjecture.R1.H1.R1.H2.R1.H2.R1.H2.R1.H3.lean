import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A rank-eleven letter from 89 states

The proof combines three-orbit and four-orbit estimates with projection
to a shortest odd cycle. The latter supplies both palettes (7 and 9)
on the eleven labels. A terminal component argument handles transients.

Based on sections 51–55 of cerny-proof-notes by @wzcxykcywl233, including
the short-exit argument of @neiam00 and the direct proof of the graph
bound of Beaudou, Foucaud and Naserasr, Discrete Applied Mathematics 319
(2022), Corollary 5. All graph lemmas are proved below.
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

namespace FourPhysical
open ChromaticFive Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*}
end FourPhysical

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

namespace SixPrice
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
end SixPrice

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

namespace LongReturns.SevenFrontier
open Finset ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.SevenFrontier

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
open Finset SaturatedRows ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.OrbitWindow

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
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G Z : Type*}

end LongReturns.OrbitWindow

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G : Type*}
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

namespace LongReturns.SevenSplice
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
end LongReturns.SevenSplice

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
open Finset WeightedBallGrowth SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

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

namespace LongReturns.SplitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q]
variable [DecidableEq Q]
end LongReturns.SplitWindow

namespace RankSevenFromTwentyOne
open Finset LongReturns LongReturns.OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end RankSevenFromTwentyOne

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
open Finset LowWord.Reuse ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.OrbitWindow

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

namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type} [Fintype Q] [DecidableEq Q] {r : ℕ}

section
variable {γ I : Type} [Fintype I] [DecidableEq I]

theorem coverPair (D : DFA γ I) (perm : ∀ b,Function.Injective (fun i => D.step i b))
    (n : Fintype.card I=r) (big : 7≤r) (F U : Finset I) (fc : F.card=2) (un : U.Nonempty)
    (uf : U⊆F) (su : Closed D U)
    (only : ∀ S : Finset I,S.Nonempty → S≠univ → Closed D S → S=U ∨ S=Uᶜ)
    (T : Finset I) (tc : T.card=r-2) (part : ∃ i∈T,i∈U) :
    (∃ w : List γ,w.length≤2 ∧ F⊆T.image (fun i => D.evalFrom i w)) ∨
    (U.card=2 ∧ ∃ X : Finset I,X.card=r-1 ∧ ∀ x∈X,∀ y∈X,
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
  have ec : E.card=r-U.card:=by rw [show E=Uᶜ from rfl,card_compl,n]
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
      have xc : (T.erase f).card=r-3:=by rw [card_erase_of_mem ft,tc];omega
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
    have size : ((Tᶜ).erase r).card=1:=by rw [card_erase_of_mem rT,card_compl,n,tc];omega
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
  refine Or.inr ⟨u2,insert g E,by rw [card_insert_of_notMem (show g∉E by simpa [E] using gu),ec,u2];omega,?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|xe <;> rcases mem_insert.mp hy with rfl|ye
  · obtain ⟨w,wl,h,_⟩:=allg _ ze;exact ⟨w,wl,h,h⟩
  · exact allg _ ye
  · obtain ⟨w,wl,h,k⟩:=allg _ xe;exact ⟨w,wl,k,h⟩
  · obtain ⟨w,wl,out⟩:=fresh {x,y} card_le_two
    simp only [mem_insert,mem_singleton,not_or] at out
    exact ⟨w,wl,covers w _ xe out.1,covers w _ ye out.2⟩

end

omit [DecidableEq Q] in
theorem oneMissing (big : 7≤r) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : (Fin r)→(Fin r)) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) :
    Turn M e (r-1) (Fintype.card Q-(r-1)+1+1+h.length):=by
  classical
  intro X xc
  let R:=univ.image s
  by_cases easy : ¬Set.InjOn s X
  · unfold Set.InjOn at easy
    push Not at easy
    obtain ⟨x,hx,y,hy,eq,d⟩:=easy
    exact ⟨h,s,by omega,gate,x,hx,y,hy,d,eq⟩
  have inj : Set.InjOn s X:=not_not.mp easy
  have low : (r-1)≤R.card:=by
    have sub : X.image s⊆R:=image_mono s (subset_univ _)
    rw [←xc,←card_image_of_injOn inj]
    exact card_le_card sub
  have high : R.card≤(r-1):=by
    by_contra! ge
    have ub:=R.card_le_univ
    have eq : R.card=(univ : Finset (Fin r)).card:=by simp only [card_univ,Fintype.card_fin] at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin r))))
  let f (q : Q) : R:=⟨s (c q),mem_image_of_mem _ (mem_univ _)⟩
  have sur : Function.Surjective f:=by
    intro r
    obtain ⟨i,_,eq⟩:=mem_image.mp r.property
    obtain ⟨q,rfl⟩:=onto i
    exact ⟨q,Subtype.ext eq⟩
  let j : R ≃ X:=Fintype.equivOfCardEq (by simp only [Fintype.card_coe];omega)
  obtain ⟨w,wl,loss⟩:=short_fiber_collision M hs f sur (fun i => e (j i).val) (by rw [Fintype.card_coe];omega)
  unfold Function.Injective at loss
  push Not at loss
  obtain ⟨r,t,eq,ne⟩:=loss
  rw [Fintype.card_coe] at wl
  exact ⟨(w++[a])++h,fun i => s (c (M.evalFrom (e i) w)),by simp;omega,
    fun i => by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];change M.evalFrom (M.step _ a) h=_;rw [entry,gate],
    _,(j r).property,_,(j t).property,fun he => ne (j.injective (Subtype.ext he)),congrArg Subtype.val eq⟩

omit [Fintype Q] [DecidableEq Q] in
theorem rawTwo (M : DFA α Q) (a : α) (e : (Fin r)→Q) (c : Q→(Fin r)) (entry : ∀ q,M.step q a=e (c q))
    (j : ℕ) (w : List (Letter α j)) (wl : w.length≤2) :
    ∃ r : List α,r.length≤2*(j+1) ∧ ∀ i,M.evalFrom (e i) r=e ((action M e c j).evalFrom i w):=by
  have lim (u : List (Letter α j)) : cost fee u≤u.length*(j+1):=by
    induction u with
    | nil => simp
    | cons b u ih =>
      simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
      have :=b.property
      omega
  obtain ⟨r,rl,eff⟩:=realize M a e c entry j w
  exact ⟨r,rl.trans ((lim w).trans (Nat.mul_le_mul_right _ wl)),eff⟩

omit [Fintype Q] [DecidableEq Q] in
theorem land (M : DFA α Q) (e : (Fin r)→Q) (X : Finset (Fin r)) (u : List α) (f : (Fin r)→(Fin r))
    (act : ∀ i,M.evalFrom (e i) u=e (f i)) (v : List α) (g : (Fin r)→(Fin r))
    (eff : ∀ i,M.evalFrom (e i) v=e (g i))
    (x y : (Fin r)) (ne : x≠y) (eq : g x=g y)
    (xx : x∈X.image f) (yy : y∈X.image f) :
    ∃ w : List α,∃ d : (Fin r)→(Fin r),w.length≤u.length+v.length ∧ (∀ i,M.evalFrom (e i) w=e (d i)) ∧
      ∃ i∈X,∃ l∈X,i≠l ∧ d i=d l:=by
  obtain ⟨i,hi,ix⟩:=mem_image.mp xx
  obtain ⟨l,hl,ly⟩:=mem_image.mp yy
  refine ⟨u++v,g ∘ f,by simp,fun z => by rw [DFA.evalFrom_of_append,act,eff];rfl,
    i,hi,l,hl,fun h => ne (by rw [←ix,←ly,h]),?_⟩
  simp [ix,ly,eq]

theorem approach (big : 7≤r) (M : DFA α Q) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (ei : Function.Injective e)
    (U T : Finset (Fin r)) (tc : T.card=(r-2)) (m : ℕ) (rich : U.card+m≤(pool c U).card) (un : U.Nonempty) :
    ∃ w : List α,w.length≤Fintype.card Q-(U.card+m+(r-3)) ∧ ∃ i∈T,c (M.evalFrom (e i) w)∈U:=by
  classical
  by_contra! none
  have tn : T.Nonempty:=card_pos.mp (by omega)
  have pos:=card_pos.mpr un
  have proper : (pool c U)ᶜ≠univ:=by
    intro eq
    have n:=congrArg Finset.card eq
    rw [card_compl,card_univ] at n
    have top:=(pool c U).card_le_univ
    omega
  have b:=short_ball M reach (T.image e) (pool c U)ᶜ (tn.image _) proper
    (Fintype.card Q-(U.card+m+(r-3))) (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
      exact mem_compl.mpr (fun h => none w wl i hi (mem_filter.mp h).2))
  rw [card_image_of_injective _ ei,card_compl] at b
  omega

set_option maxHeartbeats 900000 in
theorem twoMissing (big : 7≤r) (M : DFA α Q) (a : α) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : (Fin r)→Q) (c : Q→(Fin r)) (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (j m : ℕ) (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (h : List α) (s : (Fin r)→(Fin r)) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : (Fin r)) (ne : x≠y) (hit : s x=s y)
    (U : Finset (Fin r)) (un : U.Nonempty) (uf : U⊆{x,y}) (su : Closed (action M e c j) U)
    (rich : U.card+m≤(pool c U).card)
    (only : ∀ S : Finset (Fin r),S.Nonempty → S≠univ → Closed (action M e c j) S → S=U ∨ S=Uᶜ)
    (B : ℕ) (six : Turn M e (r-1) B)
    (C : ℕ) (c₁ : Fintype.card Q-(m+(r-2))+1+2*(j+1)+h.length≤C)
    (c₂ : Fintype.card Q-(m+(r-1))+1+2*(j+1)+B≤C) :
    Turn M e (r-2) C:=by
  classical
  intro T tc
  obtain ⟨w,wl,i,hi,inU⟩:=approach big M reach e c ei U T tc m rich un
  let V:=T.image (ret M e c w)
  have eff (i : (Fin r)) : M.evalFrom (e i) (w++[a])=e (ret M e c w i):=by simp [ret,row,DFA.evalFrom_of_append,entry]
  have pos:=card_pos.mpr un
  by_cases inj : Set.InjOn (ret M e c w) T
  swap
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,ii,l,li,eq,d⟩:=inj
    exact ⟨w++[a],_,by simp;omega,eff,i,ii,l,li,d,eq⟩
  have vc : V.card=(r-2):=(card_image_of_injOn inj).trans tc
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun r => D.step r b):=perm _ b.property
  have part : ∃ q∈V,q∈U:=⟨_,mem_image_of_mem _ hi,inU⟩
  have setup (t : List (Letter α j)) (tl : t.length≤2) :
      ∃ z : List α,z.length≤w.length+1+2*(j+1) ∧
        ∀ q,M.evalFrom (e q) z=e (D.evalFrom (ret M e c w q) t):=by
    obtain ⟨r,rl,act⟩:=rawTwo M a e c entry j t tl
    exact ⟨(w++[a])++r,by simp;omega,fun q => by rw [DFA.evalFrom_of_append,eff,act]⟩
  have lift (t : List (Letter α j)) (q : (Fin r)) (mem : q∈V.image (fun r => D.evalFrom r t)) :
      q∈T.image (fun i => D.evalFrom (ret M e c w i) t):=by
    simpa [V,image_image,Function.comp_def] using mem
  rcases coverPair D ip (Fintype.card_fin _) big _ U (card_pair ne) un uf su only V vc part with left|right
  · obtain ⟨t,tl,safe⟩:=left
    obtain ⟨z,zl,act⟩:=setup t tl
    obtain ⟨r,f,rl,fr,red⟩:=land M e T z _ act h s gate x y ne hit
      (lift _ _ (safe (by simp))) (lift _ _ (safe (by simp)))
    exact ⟨r,f,by omega,fr,red⟩
  · obtain ⟨u2,X,xc,pair⟩:=right
    obtain ⟨v,g,vl,gv,p,hp,q,hq,d,eq⟩:=six _ xc
    obtain ⟨t,tl,xx,yy⟩:=pair p hp q hq
    obtain ⟨z,zl,act⟩:=setup t tl
    obtain ⟨r,f,rl,fr,red⟩:=land M e T z _ act v g gv p q d eq (lift _ _ xx) (lift _ _ yy)
    exact ⟨r,f,by omega,fr,red⟩

omit [Fintype Q] [DecidableEq Q] in
theorem loosen {M : DFA α Q} {e : Fin r → Q} {i A B : ℕ}
    (h : Turn M e i A) (le : A ≤ B) : Turn M e i B := by
  intro X xc
  obtain ⟨w,f,wl,hw,red⟩:=h X xc
  exact ⟨w,f,wl.trans le,hw,red⟩

set_option maxHeartbeats 1000000 in
theorem middleTurns (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ q t : Q,∃ w : List α,M.evalFrom q w=t)
    (big : 7≤r) (e : Fin r→Q) (c : Q→Fin r) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (j l m A C : ℕ) (jm : j ≤ m) (lm : l ≤ m) (before : m<v.length)
    (third : Fintype.card Q<r+3*l) (room : Fintype.card Q<r+2*m+j)
    (first : m+1+(l+1)+(v.length+1)≤A) (cheap : 2*(j+1)+(v.length+1)≤A)
    (solo : Fintype.card Q-(m+(r-2))+1+2*(j+1)+(v.length+1)≤C)
    (both : Fintype.card Q-(m+(r-1))+1+2*(j+1)+
      (Fintype.card Q-(r-1)+1+1+(v.length+1))≤C) :
    Turn M e (r-1) A ∨ Turn M e (r-2) C := by
  classical
  have perm (u : List α) (ul : u.length ≤ m) :=earlier u (by omega)
  by_cases miss : Trans M e c m
  · have two:=thirds M reach e c l m lm (by simpa using third) (fun u hu=>perm u (by omega))
    have turn:=(turns M a e c entry (by simp;omega) l m lm perm miss two v bad).1
    rw [Fintype.card_fin] at turn
    exact Or.inl (loosen turn first)
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin r) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have coll : ∃ x y : (Fin r),x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset (Fin r):={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans jm)
  by_cases out : ∀ i : (Fin r),∃ w : List (Letter α j),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset (Fin r)) (hc : H.card=Fintype.card (Fin r)-(r-1)) :
        ∃ w : List (Letter α j),cost fee w≤2*(j+1) ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F:=by
      obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by rw [Fintype.card_fin] at hc;omega)
      obtain ⟨w,wl,d⟩:=out i
      have lim (t : List (Letter α j)) : cost fee t≤t.length*(j+1):=by
        induction t with
        | nil => simp
        | cons b t ih =>
          simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
          have :=b.property
          omega
      exact ⟨w,(lim w).trans (Nat.mul_le_mul_right _ wl),by simpa using d⟩
    have step:=fromAvoid M e D fee ip (realize M a e c entry j) h s gate x y ne hit (r-1) (2*(j+1)) avoid
    exact loosen step (by omega)
  · right
    push Not at out
    obtain ⟨i,stay⟩:=out
    obtain ⟨U,un,uf,su⟩:=trapped D F fc i stay
    have proper : U≠univ:=by
      intro eq;have b:=card_le_card uf;rw [eq,card_univ,Fintype.card_fin] at b;omega
    obtain ⟨_,rich,only⟩:=inherit M reach e c ei onto j m jm
      (by simpa using room) perm miss U un proper su
    have back:=oneMissing big M hs a e c onto entry h s gate bad
    exact twoMissing big M a reach e c ei entry j m (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ back C (by omega) (by omega)
end LongReturns.NearWindow

namespace LongReturns.CommonCore
open Finset ChromaticFive
variable {I : Type*} [DecidableEq I]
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

namespace LongReturns.OddPrices
open Finset ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
set_option maxRecDepth 4096 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+330≤35*b.length+26*u9.length+60*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) b rank _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤87*b.length+86*Fintype.card Q-564 := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+535≤49*b.length+38*u10.length+86*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) u10 r10 _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩
end LongReturns.OddPrices

namespace LongReturns.SplitWindow
open Finset
end LongReturns.SplitWindow

namespace LongReturns.SplitWindow
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth
variable {α Q : Type}
end LongReturns.SplitWindow

namespace LongReturns.GenericHoles
open Finset WeightedBallGrowth
variable {γ I : Type*} [Fintype I] [DecidableEq I]
end LongReturns.GenericHoles

namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive SplitWindow
variable {α Q I : Type} [Fintype I] [DecidableEq I]
end LongReturns.Window54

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

theorem liftRank (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r q F : ℕ)
    (rank : (univ.image (fun x => M.step x a)).card≤r) (ge : q≤Fintype.card Q)
    (lo : 2≤q) (rf : r≤F) (fq : F+2≤q) (tiny : 2^(r-2)+1≤(F-r)*q)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=r →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → r≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤cap q (Fintype.card I))
    (small : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card≤r-1 → r-1≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤F*Fintype.card I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  let n:=Fintype.card Q
  have gn : q≤n := ge
  have bound : F*n≤(n-1)^2 := by
    have u:=Nat.mul_le_mul_right n (show F≤n-2 by omega)
    obtain ⟨b,eq⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw [eq,show 2+b-2=b by omega] at u
    rw [eq,show 2+b-1=b+1 by omega]
    nlinarith
  refine RankSplice.assemble M hs a r n rfl rank (cap q) (fun m => F*m) _ hard small
    (by simp [cap,not_lt.mpr gn,n]) bound ?_ ?_ ?_
  · intro m lt _
    unfold cap
    split
    · have top:=Nat.pow_le_pow_left (show q-1≤n-1 by omega) 2
      have one:=Nat.pow_le_pow_left (show 1≤q-1 by omega) 2
      change _≤(n-1)^2
      omega
    · exact Nat.pow_lt_pow_left (show m-1<n-1 by omega) (by decide : 2≠0)
  · intro m lt _
    have ne : r≠F := by
      intro eq
      rw [eq,Nat.sub_self,zero_mul] at tiny
      exact Nat.not_succ_le_zero _ tiny
    have h:=Nat.mul_le_mul_right (n-m) (show r+1≤F by omega)
    have eq : F*n=F*m+F*(n-m) := by rw [←Nat.mul_add,Nat.add_sub_of_le lt.le]
    rw [Nat.add_mul,one_mul] at h
    change _≤(n-1)^2
    omega
  · have h:=tiny.trans (Nat.mul_le_mul_left (F-r) gn)
    have z:=Nat.add_le_add_right h (r*n)
    rw [←Nat.add_mul,Nat.sub_add_cancel rf] at z
    exact z.trans bound
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def bill (n d A W J : ℕ) := 13*d+4*A+6*W+7*n+12+4*J
def freeBill (n d K L : ℕ) := bill n d (2*L) (min (K+4*L) (toll K L)) (n-2)
def closedBill (n d K L : ℕ) := bill n d (K+L) (toll K L) (min (n-2) (4*L))
end LongReturns.Window54

namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.NearWindow

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset WeightedBallGrowth ChromaticFive SplitWindow OrbitWindow SaturatedRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
end LongReturns.OrbitWindow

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
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
end LongReturns.OrbitWindow

namespace LongReturns.Window54
open Finset ChromaticFive LowWord.Reuse OrbitWindow SaturatedRows NearWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.NearWindow

namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.NearWindow

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
end LongReturns.Window54

namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advancePrime (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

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

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem elevenPrimeLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+478≤91*Fintype.card Q := by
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
  let x := a::(v++[a])
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := by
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
    have sub : univ.image (fun q => M.evalFrom q x) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show x=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z7,l7,r7⟩ := advancePrime M 8 _ p8 z rz
  have p7 := reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide) (by decide) (by decide) r11 _ p8
  obtain ⟨z6,l6,r6⟩ := advancePrime M 7 _ p7 z7 r7
  have p6 := reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide) (by decide) (by decide) r11 _ p7
  obtain ⟨z5,l5,r5⟩ := advancePrime M 6 _ p6 z6 r6
  have p5 := reuse M hs x 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p6
  obtain ⟨z4,l4,r4⟩ := advancePrime M 5 _ p5 z5 r5
  have p4 := reuse M hs z 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p5
  obtain ⟨z3,l3,r3⟩ := advancePrime M 4 _ p4 z4 r4
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨z2,l2,r2⟩ := advancePrime M 3 _ p3 z3 r3
  obtain ⟨w,wl,hw⟩ := advancePrime M 2 _ p2 z2 r2
  simp only [List.length_singleton] at l6 l5 l4 l3 l2 wl
  have price : w.length+32≤28*v.length+54*(k+1)+4*(l+1)+12*toll (k+1) (l+1)+24*Fintype.card Q := by omega
  unfold toll at price
  exact ⟨w,sync_of_one M hw,by omega⟩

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

end LongReturns.SplitEleven

namespace LongReturns.SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem middle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 88≤Fintype.card Q) (hi : Fintype.card Q≤101)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+550≤98*Fintype.card Q := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=(n-11)/3+1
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
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10) (by omega)
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19) :=
    SplitWindow.relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22) :=
    SplitWindow.relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (5*d+10*n-42) :=
    SplitWindow.relax (reuse M hs u8 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r8 _ p5) (by omega)
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (10*d+21*n-103) :=
    SplitWindow.relax (reuse M hs u6 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r6 _ p4) (by omega)
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p2 : PairIn M 2 ((10*d+21*n-103)+(2*d+6*n-22)+n) := by
    by_cases tr : Trans M e c k
    · exact SplitWindow.relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
    exact quotePair M hs reach a e c ei onto entry k good tr (by omega)
      u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  have paid : w.length+375≤35*d+80*n := by omega
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.SplitEleven

namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongEleven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 96 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<96 then 9024 else 9025+190*(Fintype.card Q-96))≤cap 96 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 96 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 96 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : 88≤Fintype.card Q ∧ Fintype.card Q≤101 ∧ (Fintype.card Q-11)/3+1<v.length := by
    split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=SplitEleven.middle M hs a cases.1 cases.2.1 reach e c ei onto entry v bad earlier
    cases.2.2 (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom96 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 96≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 96 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongEleven D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

namespace LongReturns.CrossTen
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth SplitWindow ChromaticFive
variable {α Q : Type}
abbrev J := Fin 10
variable [Fintype Q]

end LongReturns.CrossTen

namespace LongReturns.CrossTen
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse NearWindow Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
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

theorem strong (pending : Pending95) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
  unfold budget
  split
  · exact strongEleven M hs a rank reach ge
  rename_i upper
  have floor : 8835≤(if Fintype.card Q=95 then 8836 else 8835) := by split <;> decide
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤8835
  · exact ⟨w,hw,cheap.trans floor⟩
  by_cases middle : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=SplitEleven.middle M hs a (by omega) (by omega)
      reach e c ei onto entry v bad earlier middle (by omega)
    exact ⟨z,hz,by omega⟩
  have n : Fintype.card Q=95:=by omega
  have d : v.length=29:=by omega
  rw [if_pos n]
  exact pending M hs a rank reach n e c ei onto entry v d bad earlier

theorem elevenFrom95_of_pending (pending : Pending95)
    (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 95≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases large : 96≤Fintype.card Q
  · exact elevenFrom96 M hs a rank large
  have n : Fintype.card Q=95:=by omega
  rw [n]
  refine RankSplice.assemble M hs a 11 95 n rank budget (fun i=>86*i) 8836
    (fun D h => strong pending D h a) ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h k m
    obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo
    unfold budget
    split_ifs <;> omega
  · intro i lt lo
    omega

end LongReturns.Boundary95

namespace LongReturns.PrimeCycle

def Adj (i j : Fin 11) : Prop :=
  (i.val+1)%11=j.val ∨ (j.val+1)%11=i.val

theorem adj (i : Fin 11) : Adj i (i+1) := Or.inl rfl
end LongReturns.PrimeCycle

namespace LongReturns.PrimeCycle
open Fin.CommRing

theorem shape (g : Fin 11 → Fin 11) (inj : Function.Injective g)
    (edges : ∀ i j,Adj i j → Adj (g i) (g j)) :
    (∀ i,g i=g 0+i) ∨ (∀ i,g i=g 0-i) := by
  have sign (i : Fin 11) : ∃ t : Fin 11,(t=1 ∨ t = -1) ∧ g (i+1)=g i+t := by
    rcases edges _ _ (adj i) with left|right
    · exact ⟨1,Or.inl rfl,(Fin.ext left).symm⟩
    · have e : g (i+1)+1=g i := Fin.ext right
      exact ⟨-1,Or.inr rfl,by rw [←e,add_neg_cancel_right]⟩
  obtain ⟨t,ht,h⟩:=sign 0
  have aux (k : ℕ) :
      g (k:Fin 11) = g 0 + (k:Fin 11)*t ∧ g ((k:Fin 11)+1)=g (k:Fin 11)+t := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.cast_succ]
      constructor
      · rw [ih.2,ih.1,add_mul,one_mul,add_assoc]
      obtain ⟨s,hs,eq⟩:=sign ((k:Fin 11)+1)
      have nonzero : t+s≠0 := by
        intro he
        rw [ih.2,add_assoc _ t s,he,add_zero] at eq
        have e:=inj eq
        rw [add_assoc] at e
        exact (show (1:Fin 11)+1≠0 by decide) (add_left_cancel (e.trans (add_zero _).symm))
      have st : s=t := by
        by_contra diff
        apply nonzero
        rcases ht with nt|nt <;> rcases hs with ns|ns <;> simp [nt,ns] at diff ⊢
      rwa [st] at eq
  have lin (i : Fin 11) : g i=g 0+i*t := by
    have e:=(aux i.val).1
    rwa [Fin.cast_val_eq_self] at e
  rcases ht with h|h
  · left
    intro i
    rw [lin i,h,mul_one]
  · right
    intro i
    rw [lin i,h,mul_neg_one,sub_eq_add_neg]

theorem rotation (P : Fin 11 → Prop) (x : Fin 11) (hx : P x)
    (proper : ¬∀ i,P i) (a : Fin 11) (keep : ∀ i,P i → P (a+i)) : a=0 := by
  by_contra ne
  obtain ⟨b,inv⟩:=(show ∀ c : Fin 11,c≠0 → ∃ b : Fin 11,b*c=1 by decide) a ne
  have many (m : ℕ) : P ((m:Fin 11)*a+x) := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ a,add_assoc]
      exact keep _ ih
  apply proper
  intro i
  have step:=many ((i-x)*b).val
  rwa [Fin.cast_val_eq_self,mul_assoc,inv,mul_one,sub_add_cancel] at step

end LongReturns.PrimeCycle

namespace LongReturns.PrimeCycle
open Finset

theorem smallOrbit {γ : Type} (D : DFA γ (Fin 11)) (f : Fin 11 ≃ Fin 11)
    (inj : ∀ a,Function.Injective (fun i => D.step i a))
    (adj : ∀ a i j,Adj i j → Adj (f.symm (D.step (f i) a)) (f.symm (D.step (f j) a)))
    (U : Finset (Fin 11)) (proper : U≠univ) (cl : SplitWindow.Closed D U)
    (reach : ∀ i∈U,∀ j∈U,∃ w : List γ,D.evalFrom i w=j) :
    U.card≤2 := by
  classical
  by_cases ne : U.Nonempty
  · obtain ⟨y,hy⟩:=ne
    let x:=f.symm y
    let P (i : Fin 11):=f i∈U
    have px : P x := by simp [P,x,hy]
    have pp : ¬∀ i,P i := by
      intro all
      exact proper (eq_univ_of_forall fun i => by simpa [P] using all (f.symm i))
    let g (w : List γ) (i : Fin 11):=f.symm (D.evalFrom (f i) w)
    have cons (a : γ) (w : List γ) (i : Fin 11) :
        g (a::w) i=g w (f.symm (D.step (f i) a)) := by simp [g,DFA.evalFrom_cons]
    have keep (w : List γ) (i : Fin 11) (pi : P i) : P (g w i) := by
      induction w generalizing i with
      | nil => simpa [g] using pi
      | cons a w ih =>
        rw [cons]
        apply ih
        simpa [P] using cl _ pi a
    have mono (w : List γ) : Function.Injective (g w) := by
      induction w with
      | nil => simp [g,Function.Injective]
      | cons a w ih =>
        intro i j eq
        rw [cons,cons] at eq
        exact f.injective (inj a (f.symm.injective (ih eq)))
    have edges (w : List γ) (i j : Fin 11) (h : Adj i j) : Adj (g w i) (g w j) := by
      induction w generalizing i j with
      | nil => simpa [g] using h
      | cons a w ih =>
        rw [cons,cons]
        exact ih _ _ (adj a _ _ h)
    have cases (w : List γ) : (∀ i,g w i=i) ∨ (∀ i,g w i=g w 0-i) := by
      rcases shape _ (mono w) (edges w) with rot|rev
      · have z:=rotation P x px pp (g w 0) (fun i hi => by rw [←rot];exact keep w i hi)
        exact Or.inl fun i => by rw [rot i,z,zero_add]
      exact Or.inr rev
    have pair : ∃ z : Fin 11,∀ w : List γ,g w x=x ∨ g w x=z := by
      by_cases h : ∃ v : List γ,∀ i,g v i=g v 0-i
      · obtain ⟨v,hv⟩:=h
        refine ⟨g v x,?_⟩
        intro w
        rcases cases w with hw|hw
        · exact Or.inl (hw x)
        have zero:=rotation P x px pp (g w 0-g v 0) (by
          intro i hi
          have hi':=keep w _ (keep v i hi)
          rw [hw _,hv i,show g w 0-(g v 0-i)=g w 0-g v 0+i by abel] at hi'
          exact hi')
        right
        rw [hw x,hv x,sub_eq_zero.mp zero]
      refine ⟨x,fun w => Or.inl (((cases w).resolve_right (fun e => h ⟨w,e⟩)) x)⟩
    obtain ⟨z,hz⟩:=pair
    have sub : U ⊆ {f x,f z} := by
      intro j hj
      obtain ⟨w,hw⟩:=reach _ px j hj
      have lim:=hz w
      simp only [g,hw] at lim
      simp only [mem_insert,mem_singleton]
      exact lim.imp (fun h => (f.symm_apply_eq.mp h)) (fun h => f.symm_apply_eq.mp h)
    have le:=card_le_card sub
    by_cases eq : f x=f z
    · simp [eq] at le
      omega
    simpa [card_pair eq] using le
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  decide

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

theorem lift (M : DFA α Q) (e : Fin r→Q) (B T : ℕ)
    (paint : Paint M e (r-1) B)
    (g : γ → Fin r → Fin r)
    (realize : ∀ a,∃ w : List α, w.length≤T ∧ ∀ i,M.evalFrom (e i) w=e (g a i))
    (no : ∀ f,¬Preserves g f) :
    Paint M e r (B+T) := by
  classical
  let R (i j : Fin r) := ¬Cheap M B (e i) (e j)
  let S (i j : Fin r) := ¬Cheap M (B+T) (e i) (e j)
  have sub (i j) (h : S i j) : R i j := by
    rintro ⟨w,wl,eq⟩
    exact h ⟨w,by omega,eq⟩
  have small (X : Finset (Fin r)) (sz : X.card<r) :
      ∃ col : Fin r→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
    obtain ⟨col,ok⟩:=paint X (by omega)
    exact ⟨col,fun i hi j hj h eq => h (ok i hi j hj eq)⟩
  have colors : ∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j := by
    by_contra fail
    obtain ⟨f,cycle,chord⟩:=rigid R S (fun _ _ h p => h p.symm) (fun _ _ h p => h p.symm)
      sub small fail
    apply no f
    intro a i j adj
    apply chord
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    obtain ⟨w,wl,act⟩:=realize a
    rintro ⟨u,ul,eq⟩
    exact cycle i j adj ⟨w++u,by rw [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,eq]⟩
  obtain ⟨col,ok⟩:=colors
  exact fun _ _ => ⟨col,fun i _ j _ eq => by by_contra h; exact ok i j h eq⟩

variable [Fintype Q] [DecidableEq Q]

theorem final (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B T : ℕ) (paint : Paint M id (r-1) B)
    (g : γ → Fin r → Fin r)
    (realize : ∀ a,∃ w : List α, w.length≤T ∧ ∀ i,M.evalFrom (e i) w=e (g a i))
    (no : ∀ f,¬Preserves g f) :
    PairIn M 2 (B+T+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _ (lift M e B T (pull M e _ _ paint) g realize no)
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

theorem threeTight (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<Fintype.card I+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (X Y : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yp : Y≠univ)
    (xi : Invar M e c k X) (yi : Invar M e c k Y) :
    ∀ U : Finset I, U=X ∨ U=Y\X ∨ U=Yᶜ →
      U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  classical
  have sub := xy.le
  have yn := xn.mono sub
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => sub (eq ▸ mem_univ i)))
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr xy.2
  have dp : Y\X≠univ := fun eq =>
    yp (eq_univ_of_forall (fun i => sdiff_subset (show i∈Y\X from eq ▸ mem_univ i)))
  have zn : Yᶜ.Nonempty := by
    by_contra! h
    apply yp
    simpa using congrArg (fun T : Finset I => Tᶜ) h
  have zp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := yn
    exact fun h => mem_compl.mp (show i∈Yᶜ by rw [h];exact mem_univ _) hi
  have di : Invar M e c k (Y\X) := by intro w wl i;simp only [mem_sdiff,yi w wl i,xi w wl i]
  have zi : Invar M e c k Yᶜ := by intro w wl i;simp only [mem_compl,yi w wl i]
  have a := grow M reach e c ei onto X xn xp k xi
  have b := grow M reach e c ei onto (Y\X) dn dp k di
  have d := grow M reach e c ei onto Yᶜ zn zp k zi
  have ps : pool c X⊆pool c Y := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have ds : pool c (Y\X)=pool c Y\pool c X := by ext q;simp [pool]
  have zs : pool c Yᶜ=(pool c Y)ᶜ := by ext q;simp [pool]
  have dc : (Y\X).card=Y.card-X.card := card_sdiff_of_subset sub
  have pc : (pool c (Y\X)).card=(pool c Y).card-(pool c X).card :=
    ds ▸ card_sdiff_of_subset ps
  have zc := card_compl Y
  have qc : (pool c Yᶜ).card=Fintype.card Q-(pool c Y).card := by rw [zs,card_compl]
  have nx:=card_le_card sub
  have ny:=Y.card_le_univ
  have px:=card_le_card ps
  have py:=(pool c Y).card_le_univ
  have take (U : Finset I) (un : U.Nonempty) (up : U≠univ) (ui : Invar M e c k U)
      (cap : (pool c U).card < U.card+k+l) :
      U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j :=
    ⟨un,up,fun w h => ui w (h.trans lk),tightOrbit M reach e c ei onto l k lk perm U up ui cap⟩
  rintro U (rfl|rfl|rfl)
  · exact take _ xn xp xi (by omega)
  · exact take _ dn dp di (by omega)
  · exact take _ zn zp zi (by omega)

theorem largeOrbitAt (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<Fintype.card I+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ U : Finset I, Fintype.card I≤3*U.card ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk size perm X Y xn xy yp xi yi
  have existsBig : ∃ U : Finset I,(U=X ∨ U=Y\X ∨ U=Yᶜ) ∧ Fintype.card I≤3*U.card := by
    by_cases hx : Fintype.card I≤3*X.card
    · exact ⟨X,Or.inl rfl,hx⟩
    by_cases hd : Fintype.card I≤3*(Y\X).card
    · exact ⟨Y\X,Or.inr (Or.inl rfl),hd⟩
    have dc : (Y\X).card=Y.card-X.card := card_sdiff_of_subset xy.le
    have zc := card_compl Y
    have nx:=card_le_card xy.le
    have ny:=Y.card_le_univ
    exact ⟨Yᶜ,Or.inr (Or.inr rfl),by omega⟩
  obtain ⟨U,which,large⟩:=existsBig
  exact ⟨U,large,(tight U which).2⟩

theorem largeOrbit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (pos : 1≤k) (size : Fintype.card Q≤11+3*k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ U : Finset (Fin 11),4≤U.card ∧ U≠univ ∧ Invar M e c 1 U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α 1), (action M e c 1).evalFrom i w=j := by
  obtain ⟨U,big,rest⟩:=largeOrbitAt M reach e c ei onto 1 k pos
    (by rw [Fintype.card_fin];omega) perm multi
  rw [Fintype.card_fin] at big
  exact ⟨U,by omega,rest⟩
end LongReturns.Window55

namespace LongReturns.SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (inc)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOddLastEleven (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

theorem quoteTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) (chain : Two M e c k k)
    (x : List α) (rx : (univ.image (fun q => M.evalFrom q x)).card≤10) (ge : 11≤Fintype.card Q)
    (B C D E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p4 : PairIn M 4 D) (p7 : PairIn M 7 E) (p9 : PairIn M 9 F)
    (cross : D+29*(k+1)≤B+C) (room : D+Fintype.card Q+E+F+x.length≤B+1) :
    PairIn M 2 (B+C+Fintype.card Q) := by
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
  exact SplitWindow.relax (OddCycle.ten M hs (by omega) x rx _ _ _ _ better p5 p7 p9) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem at95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=95)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length=29) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (third : ¬Trans M e c 28 → ¬Two M e c 28 28 → ∀ B C E F : ℕ,
       PairIn M 3 B → PairIn M 5 C → PairIn M 7 E → PairIn M 9 F →
       PairIn M 2 (B+C+E+F+2+Fintype.card Q)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8834 := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=28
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
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10) (by omega)
  obtain ⟨u9,l9,r9⟩:=advanceOddLastEleven M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=advanceOddLastEleven M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19) :=
    SplitWindow.relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=advanceOddLastEleven M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=advanceOddLastEleven M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=advanceOddLastEleven M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22) :=
    SplitWindow.relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=advanceOddLastEleven M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (5*d+10*n-42) :=
    SplitWindow.relax (reuse M hs u8 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r8 _ p5) (by omega)
  obtain ⟨u3,l3,r3⟩:=advanceOddLastEleven M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (10*d+21*n-103) :=
    SplitWindow.relax (reuse M hs u6 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r6 _ p4) (by omega)
  obtain ⟨u2,l2,r2⟩:=advanceOddLastEleven M 3 _ p3 u3 r3
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p2 : PairIn M 2 ((10*d+21*n-103)+(2*d+6*n-22)+(d+4*n-22)+(d+2*n-14)+2+n) := by
    by_cases tr : Trans M e c k
    · exact SplitWindow.relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
    by_cases chain : Two M e c k k
    · exact SplitWindow.relax (quoteTwo M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)) (by omega)
    exact third tr chain _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOddLastEleven M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.SplitEleven

namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow SplitWindow ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem orbitPair (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : Fin 11→Q) (c : Q→Fin 11) (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (U : Finset (Fin 11)) (big : 3≤U.card) (proper : U≠univ) (st : Invar M e c l U)
    (connected : ∀ i∈U,∀ j∈U,∃ w : List (Letter α l),(action M e c l).evalFrom i w=j)
    (B C E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p7 : PairIn M 7 E) (p9 : PairIn M 9 F) :
    PairIn M 2 (B+C+E+F+(l+1)+Fintype.card Q) := by
  let D:=action M e c l
  let g (b : Letter α l) (i : Fin 11) := D.step i b
  have no : ∀ f,¬TightOdd.Preserves g f := by
    intro f yes
    have changeAdj (i j : Fin 11) : PrimeCycle.Adj i j ↔ TightOdd.Adj i j := by
      unfold PrimeCycle.Adj TightOdd.Adj
      omega
    have small:=PrimeCycle.smallOrbit D f (fun b => perm b.val b.property)
      (fun b i j h => (changeAdj _ _).mpr (yes b i j ((changeAdj i j).mp h)))
      U proper (fun i hi b => (st b.val b.property i).mpr hi) connected
    omega
  have words (b) : ∃ w : List α,w.length≤l+1 ∧ ∀ i,M.evalFrom (e i) w=e (g b i) := by
    refine ⟨b.val++[a],by simp;exact b.property,?_⟩
    intro i
    rw [DFA.evalFrom_of_append]
    exact entry _
  have paint:=OddCycle.globalStep M 8 _ F (by decide) (OddCycle.eightPaint M B C E p3 p5 p7) p9
  have price:=TightOdd.final M hs [a] e c entry (B+C+E+F) (l+1) paint g words no
  simpa only [List.length_singleton,Nat.add_right_comm _ 1 (Fintype.card Q),
    Nat.add_sub_cancel] using price

theorem exactDepth (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=95) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length=29) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8834 := by
  apply SplitEleven.at95 M hs a size reach e c ei onto entry v depth bad earlier
  intro _ multi
  obtain ⟨U,big,proper,st,connected⟩:=largeOrbit M reach e c ei onto 28 (by decide)
    (by omega) (fun u h => earlier u (by omega)) multi
  exact orbitPair M hs a e c entry 1 (fun u h => earlier u (by omega)) U
    (by omega) proper st connected

theorem pending95 : Boundary95.Pending95 := by
  intro α Q inst dec M hs a _ reach n e c ei onto entry v d bad earlier
  obtain ⟨w,hw,wl⟩:=exactDepth M hs a n reach e c ei onto entry v d bad earlier
  exact ⟨w,hw,by omega⟩

theorem elevenFrom95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 95≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  Boundary95.elevenFrom95_of_pending pending95 M hs a rank ge

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Blocked (M : DFA α Q) (e : I→Q) (R : ℕ) (i j : I) := ¬Cheap M R (e i) (e j)

omit [Fintype Q] [DecidableEq Q] in
theorem Blocked.rev {M : DFA α Q} {e : I→Q} {R : ℕ} {i j : I}
    (h : Blocked M e R i j) : Blocked M e R j i := fun q => h q.symm

omit [Fintype Q] [DecidableEq Q] in
theorem Blocked.down {M : DFA α Q} {e : I→Q} {R S : ℕ} {i j : I}
    (h : Blocked M e R i j) (sl : S≤R) : Blocked M e S i j := fun q => h (inc q sl)

omit [Fintype Q] [DecidableEq Q] in
theorem fourWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    {i j k m n : I} (a : Blocked M e R i j) (b : Blocked M e R j k)
    (c : Blocked M e R k m) (d : Blocked M e R m n) : Cheap M R (e i) (e n) := by
  let X : Finset I := {i,j,k,m,n}
  have xc : X.card≤6 := by
    have h₁:=card_insert_le i ({j,k,m,n} : Finset I)
    have h₂:=card_insert_le j ({k,m,n} : Finset I)
    have h₃:=card_insert_le k ({m,n} : Finset I)
    have h₄:=card_insert_le m ({n} : Finset I)
    rw [card_singleton] at h₄
    unfold X;omega
  obtain ⟨col,ok⟩:=paint X xc
  have ab : col i≠col j:=fun eq => a (ok i (by simp [X]) j (by simp [X]) eq)
  have bc : col j≠col k:=fun eq => b (ok j (by simp [X]) k (by simp [X]) eq)
  have cd : col k≠col m:=fun eq => c (ok k (by simp [X]) m (by simp [X]) eq)
  have de : col m≠col n:=fun eq => d (ok m (by simp [X]) n (by simp [X]) eq)
  exact ok i (by simp [X]) n (by simp [X]) (by omega)

omit [Fintype Q] [DecidableEq Q] in
theorem twoWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    {i j k : I} (a : Blocked M e R i j) (b : Blocked M e R j k) :
    Cheap M R (e i) (e k) := fourWalk paint a a.rev a b

omit [DecidableEq Q] in
theorem crossCut (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (R T : ℕ) (rt : R≤T) (paint : OddCycle.Paint M e 6 R)
    (fail : ¬PairIn M 2 (T+Fintype.card Q))
    (A : Finset I) (pos : A.Nonempty) (proper : A≠univ) :
    ∃ x∈A, ∃ y∉A, Blocked M e T x y := by
  have step (U : Finset I) (un : U.Nonempty) (small : U.card≤6)
      (across : ∀ x∈U,∀ y∈Uᶜ,Cheap M T (e x) (e y)) : False := by
    obtain ⟨col,ok⟩:=paint U small
    let X:=U.filter (fun i => col i=0)
    have sub : X⊆U:=filter_subset _ _
    apply fail
    apply pairSign M hs reach a e c onto entry T U un X sub _ _ across
    · intro i hi j hj
      exact inc (ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) rt
    · intro i hi j hj
      obtain ⟨a,b⟩:=mem_sdiff.mp hi
      obtain ⟨c,d⟩:=mem_sdiff.mp hj
      have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
      have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
      exact inc (ok i a j c (by omega)) rt
  by_contra! none
  have all (x : I) (hx : x∈A) (y : I) (hy : y∉A) : Cheap M T (e x) (e y) := by
    by_contra no
    exact none x hx y hy no
  by_cases small : A.card≤6
  · exact step A pos small (fun x hx y hy => all x hx y (mem_compl.mp hy))
  have pos' : Aᶜ.Nonempty := by
    by_contra! h
    apply proper
    simpa using congrArg (fun U : Finset I => Uᶜ) h
  exact step Aᶜ pos' (by rw [card_compl,Fintype.card_fin];omega)
    (fun x hx y hy => (all y (by simpa using hy) x (mem_compl.mp hx)).symm)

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

omit [Fintype Q] [DecidableEq Q] in
theorem directCliques {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    (A B C : Finset I) (b : B.Nonempty) (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C)
    (ab : ∀ i∈A, ∀ j∈B, Blocked M e R i j)
    (ca : ∀ z∈C, ∃ i∈A, Blocked M e R z i)
    (a : A.Nonempty) :
    Clique M e R A ∧ ∀ i∉A, ∀ j∉A, Cheap M R (e i) (e j) := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  have near (i : I) (hi : i∉A) : ∃ j∈A, Blocked M e R i j := by
    rcases cover i with h|h|h
    · exact (hi h).elim
    · exact ⟨x,hx,(ab x hx i h).rev⟩
    · exact ca i h
  refine ⟨fun i hi j hj => twoWalk paint (ab i hi y hy) (ab j hj y hy).rev,?_⟩
  intro i hi j hj
  obtain ⟨p,hp,u⟩:=near i hi
  obtain ⟨q,hq,v⟩:=near j hj
  exact fourWalk paint u (ab p hp y hy) (ab q hq y hy).rev v.rev

omit [Fintype Q] [DecidableEq Q] in
theorem indirectCliques {M : DFA α Q} {e : I→Q} {R T : ℕ} (rt : R≤T)
    (paint : OddCycle.Paint M e 6 R)
    (A B C : Finset I) (a : A.Nonempty) (b : B.Nonempty) (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C)
    (ab : ∀ i∈A, ∀ j∈B, ∃ z, Blocked M e R i z ∧ Blocked M e R z j)
    (ca : ∀ z∈C, ∃ i∈A, Blocked M e R z i)
    (cb : ∀ z∈C, ∃ i∈B, Blocked M e R z i)
    (cheap : ∀ i∈A, ∀ j∈B, Cheap M T (e i) (e j)) :
    Clique M e T C ∧ ∀ i∉C, ∀ j∉C, Cheap M T (e i) (e j) := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  constructor
  · intro i hi j hj
    obtain ⟨p,hp,u⟩:=ca i hi
    obtain ⟨q,hq,v⟩:=cb j hj
    obtain ⟨z,e₁,e₂⟩:=ab p hp q hq
    exact inc (fourWalk paint u e₁ e₂ v.rev) rt
  intro i hi j hj
  have parts (i : I) (hi : i∉C) : i∈A ∨ i∈B := by
    rcases cover i with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hi h).elim
  rcases parts i hi with u|u <;> rcases parts j hj with v|v
  · obtain ⟨m,e₁,e₂⟩:=ab i u y hy
    obtain ⟨n,e₃,e₄⟩:=ab j v y hy
    exact inc (fourWalk paint e₁ e₂ e₄.rev e₃.rev) rt
  · exact cheap i u j v
  · exact (cheap j v i u).symm
  · obtain ⟨m,e₁,e₂⟩:=ab x hx i u
    obtain ⟨n,e₃,e₄⟩:=ab x hx j v
    exact inc (fourWalk paint e₂.rev e₁.rev e₃ e₄) rt

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Cell (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ) (U : Finset (Fin 11)) :=
  U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧ ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j

private theorem small (x y z : ℕ) (xp : 0<x) (yp : 0<y) (zp : 0<z) (total : x+y+z=11) :
    (Nat.Coprime x y ∧ x*y+z≤18) ∨ (Nat.Coprime x z ∧ x*z+y≤18) ∨ (Nat.Coprime y z ∧ y*z+x≤18) := by
  have t : ∀ i j : Fin 11, let a:=i.val;let b:=j.val;let c:=11-a-b
          0<a → 0<b → 0<c →
          (Nat.Coprime a b ∧ a*b+c≤18) ∨ (Nat.Coprime a c ∧ a*c+b≤18) ∨
          (Nat.Coprime b c ∧ b*c+a≤18) := by decide
  have h:=t ⟨x,by omega⟩ ⟨y,by omega⟩
  dsimp only at h
  rw [show 11-x-y=z by omega] at h
  exact h xp yp zp

omit [Fintype Q] [DecidableEq Q] in
theorem threeCellsOfPartition (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (X Y : Finset (Fin 11)) (sub : X⊂Y)
    (cells : ∀ U : Finset (Fin 11), U=X ∨ U=Y\X ∨ U=Yᶜ → Cell M e c l U) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Nat.Coprime A.card B.card ∧ A.card*B.card+C.card≤18 := by
  have a:=cells X (Or.inl rfl)
  have b:=cells (Y\X) (Or.inr (Or.inl rfl))
  have d:=cells Yᶜ (Or.inr (Or.inr rfl))
  have all (i : Fin 11) : i∈X ∨ i∈Y\X ∨ i∈Yᶜ := by
    simp only [mem_sdiff,mem_compl]
    tauto
  have total : X.card+(Y\X).card+Yᶜ.card=11 := by
    rw [card_sdiff_of_subset sub.le,card_compl,Fintype.card_fin]
    have t:=card_le_card sub.le
    have u:=Y.card_le_univ
    rw [Fintype.card_fin] at u
    omega
  rcases small _ _ _ (card_pos.mpr a.1) (card_pos.mpr b.1) (card_pos.mpr d.1) total with h|h|h
  · exact ⟨X,Y\X,Yᶜ,a,b,d,all,h⟩
  · exact ⟨X,Yᶜ,Y\X,a,d,b,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,Yᶜ,X,b,d,a,fun i => by have := all i;tauto,h⟩

theorem threeCells (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Nat.Coprime A.card B.card ∧ A.card*B.card+C.card≤18 := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk (by simpa using size) perm X Y xn xy yp xi yi
  exact threeCellsOfPartition M e c l X Y xy tight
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

omit [Fintype Q] [DecidableEq Q] in
theorem spread {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (cu : Cell M e c l U) (cv : Cell M e c l V)
    (cost : R+(U.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    ∀ i∈U, ∃ j∈V, Blocked M e R i j := by
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 x hx i hi
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit D x (U.erase i)
    ⟨v,by change (action M e c l).evalFrom x v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have hit : (action M e c l).evalFrom x w=i := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,cellWord cu x hx w⟩)
  have hh:=pushHard entry cost wl h
  rw [hit] at hh
  exact ⟨_,cellWord cv y hy w,hh⟩

set_option maxHeartbeats 1200000 in
theorem triPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (bound : A.card*B.card+C.card≤18) (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') :
    PairIn M 2 (P+Q'+16*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let S:=R+(A.card*B.card-1)*(l+1)
  let T:=R+16*(l+1)
  have cp:=card_pos.mpr cc.1
  have dp:=Nat.mul_pos (card_pos.mpr ca.1) (card_pos.mpr cb.1)
  have st : S+(C.card-1)*(l+1)≤T := by
    unfold S T
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have rs : R≤S:=Nat.le_add_right _ _
  have rt : R≤T:=by omega
  have tt : S≤T:=by omega
  have ct : R+(C.card-1)*(l+1)≤T:=(Nat.add_le_add_right rs _).trans st
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  by_cases hit : ∃ x∈A,∃ y∈B,Blocked M e T x y
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
      obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
      have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from tt) wl ed
      rw [wx,wy] at p
      exact p
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint A B C cb.1 cover all ca' ca.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint B A C ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (all i hi j hj).rev) cb' cb.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h
  have low (x : I) (hx : x∈A) (y : I) (hy : y∈B) : Cheap M T (e x) (e y) := by
    by_contra no
    exact hit ⟨x,hx,y,hy,no⟩
  have ca' : ∀ z∈C,∃ i∈A,Blocked M e S z i := by
    obtain ⟨x,hx,z,hz,h⟩:=cross A ca.1 ca.2.1
    rcases cover z with az|bz|cz
    · exact (hz az).elim
    · exact (h (low _ hx _ bz)).elim
    · exact spread entry cc ca st cz hx h.rev
  have cb' : ∀ z∈C,∃ j∈B,Blocked M e S z j := by
    obtain ⟨y,hy,z,hz,h⟩:=cross B cb.1 cb.2.1
    rcases cover z with az|bz|cz
    · exact (h (low _ az _ hy).symm).elim
    · exact (hz bz).elim
    · exact spread entry cc cb st cz hy h.rev
  obtain ⟨z,hz⟩:=cc.1
  obtain ⟨x,hx,zx⟩:=ca' z hz
  obtain ⟨y,hy,zy⟩:=cb' z hz
  have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) :
      ∃ u, Blocked M e R i u ∧ Blocked M e R u j := by
    obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
    have fee : R+(A.card*B.card-1)*(l+1)≤S:=le_rfl
    have p:=pushHard entry fee wl zx.rev
    have q:=pushHard entry fee wl zy
    rw [wx] at p
    rw [wy] at q
    exact ⟨_,p,q⟩
  obtain ⟨left,right⟩:=indirectCliques rt paint A B C ca.1 cb.1 cover all
    (fun i hi => by obtain ⟨j,hj,h⟩:=ca' i hi;exact ⟨j,hj,h.down rs⟩)
    (fun i hi => by obtain ⟨j,hj,h⟩:=cb' i hi;exact ⟨j,hj,h.down rs⟩) low
  exact fail (finishCut M hs reach a e c onto entry T C left right)

end LongReturns.Window55

namespace LongReturns.Window55
open NearWindow SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOddMintEleven (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem mintMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 81≤Fintype.card Q) (hi : Fintype.card Q≤101)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+480≤94*Fintype.card Q := by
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
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 10 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤9 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 10 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs u 10 (by decide) (by omega) ru) (by omega)
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];omega)
  have finish (Z P : ℕ) (zbig : 2*n≤Z) (pbig : 2*n≤P)
      (u8 : List α) (l8 : u8.length≤Z) (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8)
      (p8 : PairIn M 8 P)
      (budget : 6*Z+12*P+5*d+26*n+447≤94*n) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+480≤94*n := by
    obtain ⟨u7,l7,r7⟩:=advanceOddMintEleven M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];omega)
    obtain ⟨u6,l6,r6⟩:=advanceOddMintEleven M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];omega)
    obtain ⟨u5,l5,r5⟩:=advanceOddMintEleven M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      SplitWindow.relax (reuse M hs u 5 10 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) ru _ p6) (by omega)
    obtain ⟨u4,l4,r4⟩:=advanceOddMintEleven M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+4*n+d+Z-4) :=
      SplitWindow.relax (reuse M hs u8 4 8 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r8 _ p5) (by omega)
    obtain ⟨u3,l3,r3⟩:=advanceOddMintEleven M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (3*P+6*n+d+2*Z-8) :=
      SplitWindow.relax (reuse M hs u6 3 6 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r6 _ p4) (by omega)
    obtain ⟨u2,l2,r2⟩:=advanceOddMintEleven M 3 _ p3 u3 r3
    have p2 : PairIn M 2 ((3*P+6*n+d+2*Z-8)+(P+3*n+d-3)+n) := by
      by_cases tr : Trans M e c k
      · exact SplitWindow.relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
      exact quotePair M hs reach a e c ei onto entry k good tr (by omega)
        u ru (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
    obtain ⟨w,wl,hw⟩:=advanceOddMintEleven M 2 _ p2 u2 r2
    exact ⟨w,sync_of_one M hw,by omega⟩
  by_cases early : 35*d+105≤14*n
  · obtain ⟨u9,l9,r9⟩:=advanceOddMintEleven M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=advanceOddMintEleven M 9 _ p9 u9 r9
    have p8 := reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p9
    exact finish (3*d+3*n-19) (d+3*n-19) (by omega) (by omega)
      u8 (by omega) r8 (SplitWindow.relax p8 (by rw [List.length_singleton];omega)) (by omega)
  let m:=d-1
  let j:=n-10-2*m
  let A:=2*d+k+2
  let C:=4*n-4*d-29
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j k m A C
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases one with small|large
  · obtain ⟨y,yl,ry⟩:=keep _ small
    have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto A small
    have q:=reuse M hs [a] 8 11 6 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
    refine finish (d+2*A+n-5) (A+2*n-12) (by omega) (by omega)
      (y++t) ?_ ?_ (SplitWindow.relax q ?_) (by omega)
    · simp at tl ⊢;omega
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp;omega
  · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first large
    have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto C large
    exact finish (2*d+n+C-5) (C+n-5) (by omega) (by omega)
      z (by omega) red (SplitWindow.relax p (by simp;omega)) (by omega)

end LongReturns.Window55

namespace LongReturns.Window55
open SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (inc)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOddCompactEleven (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem compactEleven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (J : ℕ)
    (third : ¬Trans M e c (v.length-1) → ¬Two M e c (v.length-1) (v.length-1) →
      ∀ B C : ℕ, PairIn M 3 B → PairIn M 5 C → PairIn M 7 (v.length+4*Fintype.card Q-22) →
      PairIn M 2 (B+C+J+Fintype.card Q)) (pos : 1≤v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+J := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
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
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10) (by omega)
  obtain ⟨u9,l9,r9⟩:=advanceOddCompactEleven M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=advanceOddCompactEleven M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19) :=
    SplitWindow.relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=advanceOddCompactEleven M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22) :=
    SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=advanceOddCompactEleven M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23) :=
    SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=advanceOddCompactEleven M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22) :=
    SplitWindow.relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=advanceOddCompactEleven M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (5*d+10*n-42) :=
    SplitWindow.relax (reuse M hs u8 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r8 _ p5) (by omega)
  obtain ⟨u3,l3,r3⟩:=advanceOddCompactEleven M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (10*d+21*n-103) :=
    SplitWindow.relax (reuse M hs u6 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r6 _ p4) (by omega)
  obtain ⟨u2,l2,r2⟩:=advanceOddCompactEleven M 3 _ p3 u3 r3
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p2 : PairIn M 2 ((10*d+21*n-103)+(2*d+6*n-22)+J+n) := by
    by_cases tr : Trans M e c k
    · exact SplitWindow.relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
    by_cases chain : Two M e c k k
    · exact SplitWindow.relax (quoteTwo M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)) (by omega)
    exact third tr chain _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOddCompactEleven M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem withThree (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+16*(l+1) := by
  refine compactEleven M hs a size reach e c ei onto entry v depth bad earlier _ ?_ (by omega)
  intro _ multi P R p3 p5 _
  obtain ⟨A,B,C,ca,cb,cc,cover,cop,cap⟩:=threeCells M reach e c ei onto l (v.length-1)
    (by omega) small (fun u h => earlier u (by omega)) multi
  exact triPrice M hs reach a e c onto entry l (fun u h => earlier u (by omega))
    A B C ca cb cc cover cop cap P R p3 p5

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

private theorem splitOne (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+4*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U V W : Finset (Fin 11)) (cu : Part55 M e c k U) (cv : Part55 M e c k V) (cw : Part55 M e c k W)
    (labels : U.card+V.card+W.card=11)
    (states : (pool c U).card+(pool c V).card+(pool c W).card=Fintype.card Q)
    (cover : ∀ i,i∈U ∨ i∈V ∨ i∈W)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (no : ¬Four M e c l) :
    ∀ i∈U,∀ j∈U,∃ w : List (Letter α k), (action M e c k).evalFrom i w=j := by
  classical
  intro i hi j hj
  let D := action M e c k
  let Z := univ.filter (fun x => ∃ w : List (Letter α k),D.evalFrom i w=x)
  by_contra missing
  have zi : i∈Z := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : Z⊆U := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (cu.2.2 g.val g.property _).mpr ih
  have short : Invar M e c k Z := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have jz : j∉Z := fun h => missing (mem_filter.mp h).2
  have cz : Part55 M e c k Z := ⟨⟨i,zi⟩,fun he => jz (he ▸ mem_univ _),short⟩
  let Y := U\Z
  have cy : Part55 M e c k Y := by
    refine ⟨⟨j,mem_sdiff.mpr ⟨hj,jz⟩⟩,?_,?_⟩
    · exact fun he => (mem_sdiff.mp (show i∈U\Z from (show i∈Y from he ▸ mem_univ _))).2 zi
    · intro w wl a
      simp only [Y,mem_sdiff,cu.2.2 w wl a,short w wl a]
  have ps : pool c Z⊆pool c U := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have ys : pool c Y=pool c U\pool c Z := by ext q;simp [Y,pool]
  have labs : Y.card+Z.card=U.card :=
    (congrArg (·+Z.card) (card_sdiff_of_subset sub)).trans (Nat.sub_add_cancel (card_le_card sub))
  have pools : (pool c Y).card+(pool c Z).card=(pool c U).card := by
    rw [ys,card_sdiff_of_subset ps,Nat.sub_add_cancel (card_le_card ps)]
  have price (T : Finset (Fin 11)) (ct : Part55 M e c k T) :=
    grow M reach e c ei onto T ct.1 ct.2.1 k ct.2.2
  have tight (T : Finset (Fin 11)) (ct : Part55 M e c k T)
      (h : (pool c T).card<T.card+k+l) : Cell M e c l T :=
    ⟨ct.1,ct.2.1,fun w wl => ct.2.2 w (wl.trans lk),
      tightOrbit M reach e c ei onto l k lk perm T ct.2.1 ct.2.2 h⟩
  have pV:=price V cv
  have pW:=price W cw
  have pY:=price Y cy
  have pZ:=price Z cz
  have sV:=tight V cv (by omega)
  have sW:=tight W cw (by omega)
  have sY:=tight Y cy (by omega)
  have sZ:=tight Z cz (by omega)
  apply no
  refine ⟨Z,Y,V,W,sZ,sY,sV,sW,?_,by omega,?_,uv.mono_left sub,uw.mono_left sub,
    uv.mono_left sdiff_subset,uw.mono_left sdiff_subset,vw⟩
  · intro x
    have := cover x
    simp only [Y,mem_sdiff]
    tauto
  · exact disjoint_left.mpr (fun _ hz hy => (mem_sdiff.mp hy).2 hz)

theorem fourCellsAt (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+4*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    (∃ X Y : Finset (Fin 11), X.Nonempty ∧ X⊂Y ∧ Y≠univ ∧ ∀ U : Finset (Fin 11),U=X ∨ U=Y\X ∨ U=Yᶜ →
      U.Nonempty ∧ U≠univ ∧ Invar M e c k U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j) ∨
    (∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ A.card+B.card+C.card+D.card=11 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D) := by
  classical
  by_cases large : Four M e c l
  · exact Or.inr large
  left
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have sub := xy.le
  have yn := xn.mono sub
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => sub (eq ▸ mem_univ i)))
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr xy.2
  have dp : Y\X≠univ := fun eq =>
    yp (eq_univ_of_forall (fun i => sdiff_subset (show i∈Y\X from eq ▸ mem_univ i)))
  have zn : Yᶜ.Nonempty := by
    by_contra! h
    apply yp
    simpa using congrArg (fun T : Finset (Fin 11) => Tᶜ) h
  have zp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := yn
    exact fun h => mem_compl.mp (show i∈Yᶜ by rw [h];exact mem_univ _) hi
  have di : Invar M e c k (Y\X) := by intro w wl i;simp only [mem_sdiff,yi w wl i,xi w wl i]
  have zi : Invar M e c k Yᶜ := by intro w wl i;simp only [mem_compl,yi w wl i]
  have ps : pool c X⊆pool c Y := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have ds : pool c (Y\X)=pool c Y\pool c X := by ext q;simp [pool]
  have zs : pool c Yᶜ=(pool c Y)ᶜ := by ext q;simp [pool]
  have dc : (Y\X).card=Y.card-X.card := card_sdiff_of_subset sub
  have pc : (pool c (Y\X)).card=(pool c Y).card-(pool c X).card :=
    ds ▸ card_sdiff_of_subset ps
  have zc := card_compl Y
  have qc : (pool c Yᶜ).card=Fintype.card Q-(pool c Y).card := by rw [zs,card_compl]
  have nx:=card_le_card sub
  have ny:=Y.card_le_univ
  have px:=card_le_card ps
  have py:=(pool c Y).card_le_univ
  rw [Fintype.card_fin] at ny zc
  have all (i : Fin 11) : i∈X ∨ i∈Y\X ∨ i∈Yᶜ := by
    simp only [mem_sdiff,mem_compl]
    tauto
  have xd : Disjoint X (Y\X) := disjoint_left.mpr (fun _ hx hd => (mem_sdiff.mp hd).2 hx)
  have xz : Disjoint X Yᶜ := disjoint_left.mpr (fun _ hx hz => (mem_compl.mp hz) (sub hx))
  have dz : Disjoint (Y\X) Yᶜ := disjoint_left.mpr (fun _ hd hz => (mem_compl.mp hz) (mem_sdiff.mp hd).1)
  have take:=splitOne M reach e c ei onto l k lk size perm
  have cx : Part55 M e c k X := ⟨xn,xp,xi⟩
  have cd : Part55 M e c k (Y\X) := ⟨dn,dp,di⟩
  have cz : Part55 M e c k Yᶜ := ⟨zn,zp,zi⟩
  refine ⟨X,Y,xn,xy,yp,?_⟩
  rintro U (rfl|rfl|rfl)
  · exact ⟨xn,xp,xi,take _ _ _ cx cd cz (by omega) (by omega) all xd xz dz large⟩
  · exact ⟨dn,dp,di,take _ _ _ cd cx cz (by omega) (by omega)
      (fun i => by have := all i;tauto) xd.symm dz xz large⟩
  · exact ⟨zn,zp,zi,take _ _ _ cz cx cd (by omega) (by omega)
      (fun i => by have := all i;tauto) xz.symm dz.symm xd large⟩
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def WithinThree (M : DFA α Q) (e : I→Q) (R : ℕ) (x i : I) :=
  (∃ y, Blocked M e R i y ∧ Blocked M e R y x) ∨
  (∃ y z, Blocked M e R i y ∧ Blocked M e R y z ∧ Blocked M e R z x)

omit [Fintype Q] [DecidableEq Q] in
theorem sixWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 8 R)
    {i j k m n o p : I} (a : Blocked M e R i j) (b : Blocked M e R j k)
    (c : Blocked M e R k m) (d : Blocked M e R m n) (f : Blocked M e R n o)
    (g : Blocked M e R o p) : Cheap M R (e i) (e p) := by
  let X : Finset I := {i,j,k,m,n,o,p}
  have xc : X.card≤8 := by
    have h₁:=card_insert_le i ({j,k,m,n,o,p} : Finset I)
    have h₂:=card_insert_le j ({k,m,n,o,p} : Finset I)
    have h₃:=card_insert_le k ({m,n,o,p} : Finset I)
    have h₄:=card_insert_le m ({n,o,p} : Finset I)
    have h₅:=card_insert_le n ({o,p} : Finset I)
    have h₆:=card_insert_le o ({p} : Finset I)
    rw [card_singleton] at h₆
    unfold X;omega
  obtain ⟨col,ok⟩:=paint X xc
  have ab : col i≠col j:=fun eq => a (ok i (by simp [X]) j (by simp [X]) eq)
  have bc : col j≠col k:=fun eq => b (ok j (by simp [X]) k (by simp [X]) eq)
  have cd : col k≠col m:=fun eq => c (ok k (by simp [X]) m (by simp [X]) eq)
  have de : col m≠col n:=fun eq => d (ok m (by simp [X]) n (by simp [X]) eq)
  have ef : col n≠col o:=fun eq => f (ok n (by simp [X]) o (by simp [X]) eq)
  have fg : col o≠col p:=fun eq => g (ok o (by simp [X]) p (by simp [X]) eq)
  exact ok i (by simp [X]) p (by simp [X]) (by omega)

omit [DecidableEq Q] in
theorem centerCost (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (R : ℕ) (paint : OddCycle.Paint M e 8 R)
    (x : I) (near : ∀ i, WithinThree M e R x i) :
    PairIn M 2 (R+Fintype.card Q) := by
  classical
  let X:=univ.filter fun i => ∃ y, Blocked M e R i y ∧ Blocked M e R y x
  apply finishCut M hs reach a e c onto entry R X
  · intro i hi j hj
    obtain ⟨y,b,d⟩:=(mem_filter.mp hi).2
    obtain ⟨z,f,g⟩:=(mem_filter.mp hj).2
    exact sixWalk paint b b.rev b d g.rev f.rev
  · intro i hi j hj
    obtain ⟨y,z,b,d,f⟩:=(near i).resolve_left (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨u,v,g,k,m⟩:=(near j).resolve_left (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact sixWalk paint b d f m.rev k.rev g.rev

omit [Fintype Q] [DecidableEq Q] in
theorem attachLeaves {M : DFA α Q} {e : I→Q} {R : ℕ}
    (A B C D : Finset I) (a : A.Nonempty) (b : B.Nonempty)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : ∀ x∈A,∀ y∈B,Blocked M e R x y)
    (cb : ∀ i∈C,∃ j∈B,Blocked M e R i j)
    (out : ∀ i∈D,∃ j∉D,Blocked M e R i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  have nearby (i : I) (hi : i∉D) :
      Blocked M e R i x ∨ ∃ j, Blocked M e R i j ∧ Blocked M e R j x := by
    rcases cover i with ai|bi|ci|di
    · exact Or.inr ⟨y,ab i ai y hy,(ab x hx y hy).rev⟩
    · exact Or.inl (ab x hx i bi).rev
    · obtain ⟨j,hj,q⟩:=cb i ci
      exact Or.inr ⟨j,q,(ab x hx j hj).rev⟩
    · exact (hi di).elim
  refine ⟨x,?_⟩
  intro i
  by_cases di : i∈D
  · obtain ⟨j,hj,b⟩:=out i di
    rcases nearby _ hj with f|⟨z,m,n⟩
    · exact Or.inl ⟨j,b,f⟩
    · exact Or.inr ⟨j,z,b,m,n⟩
  rcases nearby _ di with f|h
  · exact Or.inr ⟨x,y,f,ab _ hx _ hy,(ab _ hx _ hy).rev⟩
  · exact Or.inl h

end LongReturns.Window55

namespace LongReturns.Window55
open Finset
variable {α Q : Type}

private def Good (a b : ℕ) := Nat.Coprime a b ∧ a*b≤12

private theorem parityCost (a b : ℕ) (xa : 2≤a) (xb : 2≤b) (size : a+b≤7)
    (par : a%2 ≠ b%2) : Good a b := by
  have few : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=2 ∧ b=5) ∨
      (a=5 ∧ b=2) ∨ (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) := by omega
  rcases few with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold Good <;> decide

private theorem pivot (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (size : a+b+c+d=11) :
    (Good a b ∧ Good a c ∧ Good a d) ∨
    (Good b a ∧ Good b c ∧ Good b d) ∨
    (Good c a ∧ Good c b ∧ Good c d) ∨
    (Good d a ∧ Good d b ∧ Good d c) := by
  have one (n : ℕ) (h : n≤12) : Good 1 n := by simpa [Good] using h
  by_cases xa : a=1
  · subst a; exact Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩
  by_cases xb : b=1
  · subst b; exact Or.inr (Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩)
  by_cases xc : c=1
  · subst c; exact Or.inr (Or.inr (Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩))
  by_cases xd : d=1
  · subst d; exact Or.inr (Or.inr (Or.inr ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩))
  have single : (a%2≠b%2 ∧ a%2≠c%2 ∧ a%2≠d%2) ∨
      (b%2≠a%2 ∧ b%2≠c%2 ∧ b%2≠d%2) ∨
      (c%2≠a%2 ∧ c%2≠b%2 ∧ c%2≠d%2) ∨
      (d%2≠a%2 ∧ d%2≠b%2 ∧ d%2≠c%2) := by omega
  rcases single with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;right;left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;right;right
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩

private def Found (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (R : Fin 11 → Fin 11 → Prop) : Prop :=
  ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ Nat.Coprime A.card B.card ∧
      A.card*B.card≤12 ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D

private theorem startAt (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (A B C D : Finset (Fin 11)) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd' : Disjoint C D)
    (R : Fin 11 → Fin 11 → Prop)
    (cut : ∀ X : Finset (Fin 11),X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j)
    (good : Good A.card B.card ∧ Good A.card C.card ∧ Good A.card D.card) :
    Found M e c l R := by
  obtain ⟨i,hi,j,hj,r⟩:=cut _ ca.1 ca.2.1
  rcases (cover j).resolve_left hj with b|z|d
  · exact ⟨A,B,C,D,ca,cb,cc,cd,cover,good.1.1,good.1.2,⟨i,hi,j,b,r⟩,ab,ac,ad,bc,bd,cd'⟩
  · exact ⟨A,C,B,D,ca,cc,cb,cd,fun x => by have := cover x;tauto,
      good.2.1.1,good.2.1.2,⟨i,hi,j,z,r⟩,ac,ab,ad,bc.symm,cd',bd⟩
  · exact ⟨A,D,B,C,ca,cd,cb,cc,fun x => by have := cover x;tauto,
      good.2.2.1,good.2.2.2,⟨i,hi,j,d,r⟩,ad,ab,ac,bd.symm,cd'.symm,bc⟩

theorem fourCross (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (A B C D : Finset (Fin 11)) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) (total : A.card+B.card+C.card+D.card=11)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd' : Disjoint C D)
    (R : Fin 11 → Fin 11 → Prop)
    (cut : ∀ X : Finset (Fin 11),X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j) :
    ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ Nat.Coprime A.card B.card ∧
      A.card*B.card≤12 ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
  rcases pivot _ _ _ _ (card_pos.mpr ca.1) (card_pos.mpr cb.1)
    (card_pos.mpr cc.1) (card_pos.mpr cd.1) total with p|p|p|p
  · exact startAt M e c l A B C D ca cb cc cd cover ab ac ad bc bd cd' R cut p
  · exact startAt M e c l B A C D cb ca cc cd (fun x => by have := cover x;tauto)
      ab.symm bc bd ac ad cd' R cut p
  · exact startAt M e c l C A B D cc ca cb cd (fun x => by have := cover x;tauto)
      ac.symm bc.symm cd' ab ad bd R cut p
  · exact startAt M e c l D A B C cd ca cb cc (fun x => by have := cover x;tauto)
      ad.symm bd.symm cd'.symm ab ac bc R cut p
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem outsideSpread {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U : Finset I}
    (cu : Cell M e c l U) (cost : R+(U.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∉U) (h : Blocked M e T x y) :
    ∀ i∈U, ∃ j∉U, Blocked M e R i j := by
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 x hx i hi
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit D x (U.erase i)
    ⟨v,by change (action M e c l).evalFrom x v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have hit : (action M e c l).evalFrom x w=i := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,cellWord cu x hx w⟩)
  have avoid (p : List (Letter α l)) : (action M e c l).evalFrom y p∉U := by
    induction p using List.reverseRecOn with
    | nil => exact hy
    | append_singleton u g ih =>
      rw [DFA.evalFrom_of_append]
      exact fun mem => ih ((cu.2.2.1 g.val g.property _).mp mem)
  have hh:=pushHard entry cost wl h
  rw [hit] at hh
  exact ⟨_,avoid w,hh⟩

set_option maxHeartbeats 1200000 in
theorem fourPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X Y Z W : Finset I) (cx : Cell M e c l X) (cy : Cell M e c l Y)
    (cz : Cell M e c l Z) (cw : Cell M e c l W)
    (all : ∀ i,i∈X ∨ i∈Y ∨ i∈Z ∨ i∈W) (total : X.card+Y.card+Z.card+W.card=11)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (xw : Disjoint X W)
    (yz : Disjoint Y Z) (yw : Disjoint Y W) (zw : Disjoint Z W)
    (P Q' E : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') (p7 : PairIn M 7 E) :
    PairIn M 2 (P+Q'+E+11*(l+1)+Fintype.card Q) := by
  let R:=P+Q'+E
  let T:=R+11*(l+1)
  have rt : R≤T:=Nat.le_add_right _ _
  have paint : OddCycle.Paint M e 8 R:=OddCycle.pull M e _ _ (OddCycle.eightPaint M P Q' E p3 p5 p7)
  have cost (U : Finset I) : R+(U.card-1)*(l+1)≤T := by
    have ub:=U.card_le_univ
    rw [Fintype.card_fin] at ub
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt (fun U u => paint U (by omega)) fail
  obtain ⟨A,B,C,D,ca,cb,cc,cd,cover,cop,bound,⟨x,hx,y,hy,h⟩,_,ac,_,bc,_,_⟩:=
    fourCross M e c l X Y Z W cx cy cz cw all total xy xz xw yz yw zw (Blocked M e T) cross
  have ab (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
    obtain ⟨w,wl,wx,wy⟩:=productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
    have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) wl h
    rw [wx,wy] at p
    exact p
  have leaves (U : Finset I) (cu : Cell M e c l U) :
      ∀ i∈U,∃ j∉U,Blocked M e R i j := by
    obtain ⟨u,hu,v,hv,d⟩:=cross U cu.1 cu.2.1
    exact outsideSpread entry cu (cost U) hu hv d
  have proper : A∪B≠univ := by
    obtain ⟨t,ht⟩:=cc.1
    intro eq
    rcases mem_union.mp (show t∈A∪B from eq ▸ mem_univ _) with u|v
    · exact disjoint_left.mp ac u ht
    · exact disjoint_left.mp bc v ht
  obtain ⟨u,hu,v,hv,d⟩:=cross (A∪B) ⟨x,mem_union_left _ hx⟩ proper
  have alt : v∈C ∨ v∈D := by
    have q:=cover v
    simp only [mem_union] at hv
    tauto
  have center : ∃ t,∀ i,WithinThree M e R t i := by
    rcases mem_union.mp hu with ha|hb <;> rcases alt with hc|hd
    · exact attachLeaves B A C D cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cc ca (cost C) hc ha d.rev) (leaves D cd)
    · exact attachLeaves B A D C cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cd ca (cost D) hd ha d.rev) (leaves C cc)
    · exact attachLeaves A B C D ca.1 cb.1 cover ab
        (spread entry cc cb (cost C) hc hb d.rev) (leaves D cd)
    · exact attachLeaves A B D C ca.1 cb.1 (fun i => by have := cover i;tauto) ab
        (spread entry cd cb (cost D) hd hb d.rev) (leaves C cc)
  obtain ⟨t,near⟩:=center
  exact fail (SplitWindow.relax (centerCost M hs reach a e c onto entry R paint t near)
    (Nat.add_le_add_right rt _))

end LongReturns.Window55

namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem withFour (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 88≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/4+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+4*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+397≤36*v.length+84*Fintype.card Q+11*(l+1) := by
  let k:=v.length-1
  let E:=v.length+4*Fintype.card Q-22
  have bill : ∀ w : List α,w.length+375≤35*v.length+80*Fintype.card Q+(E+11*(l+1)) →
      w.length+397≤36*v.length+84*Fintype.card Q+11*(l+1) := by intro w h;omega
  have good : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u) :=
    fun u h => earlier u (by omega)
  suffices p : ¬Two M e c k k → ∀ P R : ℕ,PairIn M 3 P → PairIn M 5 R →
      PairIn M 7 E → PairIn M 2 (P+R+(E+11*(l+1))+Fintype.card Q) by
    obtain ⟨w,hw,wl⟩:=compactEleven M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      (E+11*(l+1)) (fun _ => p) (by omega)
    exact ⟨w,hw,bill w wl⟩
  intro multi P R p3 p5 p7
  rcases fourCellsAt M reach e c ei onto l k (by omega) small good multi with
    ⟨X,Y,_,xy,_,cells⟩|⟨A,B,C,D,ca,cb,cc,cd,cover,total,ab,ac,ad,bc,bd,dc⟩
  · obtain ⟨A,B,C,ca,cb,cc,cover,cop,limit⟩:=threeCellsOfPartition M e c k X Y xy cells
    exact SplitWindow.relax (triPrice M hs reach a e c onto entry k good A B C ca cb cc cover cop
      limit P R p3 p5) (by omega)
  · exact SplitWindow.relax (fourPrice M hs reach a e c onto entry l
      (fun u h => earlier u (by omega)) A B C D ca cb cc cd cover total ab ac ad bc bd dc
      P R E p3 p5 p7) (by omega)

set_option maxHeartbeats 1500000 in
theorem strongBelow95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Window54.cap 91 (Fintype.card Q) := by
  by_cases top : 95≤Fintype.card Q
  · rw [Window54.cap,if_neg (by omega)]
    exact elevenFrom95 M hs a rank.le top
  have floor : (if Fintype.card Q<91 then 8099 else 8100+180*(Fintype.card Q-91))≤Window54.cap 91 (Fintype.card Q) := by
    split
    · rename_i h
      rw [Window54.cap,if_pos h];decide
    · exact line 91 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤Window54.cap 91 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 81≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=mintMiddle M hs a bot (by omega) reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  have low : 88≤Fintype.card Q := by split at floor <;> omega
  by_cases three : (Fintype.card Q-11)/4+1<v.length
  · let l:=Fintype.card Q-11-3*(v.length-1)+1
    obtain ⟨z,hz,zl⟩:=withThree M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      l (by omega) (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-4*(v.length-1)+1
  have lk : l<v.length := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=withFour M hs a low reach e c ei onto entry v (by omega) bad earlier
    l lk (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom91 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 91≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 91 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongBelow95 D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window55

namespace LongReturns.PrimeOrder
open TightOdd
variable {p : ℕ} [NeZero p]

theorem inc (large : 3≤p) (i : Fin p) :
    (i+1).val=i.val+1 ∨ ((i+1).val=0 ∧ i.val+1=p) := by
  have one : (1:Fin p).val=1 := by
    rw [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add,one]
  by_cases lt : i.val+1<p
  · exact Or.inl (Nat.mod_eq_of_lt lt)
  have eq : i.val+1=p := by omega
  exact Or.inr ⟨by rw [eq,Nat.mod_self],eq⟩

theorem form (large : 3≤p) (i j : Fin p) :
    Adj i j ↔ i+1=j ∨ j+1=i := by
  have ui:=(i+1).isLt
  have uj:=(j+1).isLt
  have h:=inc large i
  have q:=inc large j
  unfold Adj
  rw [Fin.ext_iff (a:=i+1),Fin.ext_iff (a:=j+1)]
  omega
open Fin.CommRing
open Finset
end LongReturns.PrimeOrder

namespace LongReturns.Window55
open Finset OddCycle TightOdd
open Fin.CommRing

set_option maxHeartbeats 1200000 in
theorem bareGeneral {I : Type} [Fintype I] (g : ℕ) (large : 7≤g)
    (bound : 4*(Fintype.card I-g)<g)
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (short : ∀ m,m<g → ¬ClosedOdd R m) (cycle : ClosedOdd R g) :
    ∃ x y : I,x≠y ∧ R x y ∧ (∃ z,∀ t,R x t → t=y ∨ t=z) ∧
      (∃ z,∀ t,R y t → t=x ∨ t=z) := by
  classical
  let _ : NeZero g:=⟨by omega⟩
  obtain ⟨v,close,edge,inj⟩:=simple R g cycle short
  let f : Fin g→I := fun i => v i.val
  have fi : Function.Injective f:=inj
  have odd:=cycle.1
  have adjacent (i : Fin g) : R (f i) (f (i+1)) := by
    have h:=edge _ i.isLt
    unfold f
    rcases PrimeOrder.inc (by omega) i with a | ⟨a,b⟩
    · rw [a];exact h
    · rw [b,close] at h
      rw [a];exact h
  have walk (i j : ℕ) (ij : i≤j) (jr : j≤g) : Walk R (j-i) (v i) (v j) := by
    refine ⟨fun x => v (i+x),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro x hx
    exact edge _ (by omega)
  have ordered (i j : Fin g) (ij : i.val≤j.val) (h : R (f i) (f j)) : Adj i j := by
    change R (v i.val) (v j.val) at h
    by_contra contra
    unfold Adj at contra
    by_cases even : (j.val-i.val)%2=0
    · exact short (j.val-i.val+1) (by omega)
        ⟨by omega,_,(walk _ _ ij j.isLt.le).cat (.one (sym _ _ h))⟩
    have back:=walk j.val g j.isLt.le le_rfl
    rw [close] at back
    exact short (i.val-0+1+(g-j.val)) (by omega)
      ⟨by omega,_,((walk 0 _ (Nat.zero_le _) i.isLt.le).cat (.one h)).cat back⟩
  have chord (i j : Fin g) (h : R (f i) (f j)) : i+1=j ∨ j+1=i := by
    apply (PrimeOrder.form (by omega) i j).mp
    rcases le_total i.val j.val with a|a
    · exact ordered i j a h
    have p:=ordered j i a (sym _ _ h)
    unfold Adj at *
    omega
  have gap (x : I) (i j : Fin g) (ij : i.val<j.val) (h : R x (f i)) (t : R x (f j)) :
      i.val+2=j.val ∨ j.val+2=i.val+g := by
    change R x (v i.val) at h
    change R x (v j.val) at t
    by_contra no
    by_cases even : (j.val-i.val)%2=0
    · have back:=walk j.val g j.isLt.le le_rfl
      rw [close] at back
      exact short (i.val-0+1+1+(g-j.val)) (by omega)
        ⟨by omega,_,(((walk 0 _ (Nat.zero_le _) i.isLt.le).cat
          (.one (sym _ _ h))).cat (.one t)).cat back⟩
    exact short (j.val-i.val+1+1) (by omega)
      ⟨by omega,_,((walk _ _ ij.le j.isLt.le).cat (.one (sym _ _ t))).cat (.one h)⟩
  let N (x : I):=univ.filter fun i => R x (f i)
  have shape (x : I) (i j : Fin g) (hi : i∈N x) (hj : j∈N x) (ne : i≠j) :
      i.val+2=j.val ∨ j.val+2=i.val+g ∨ j.val+2=i.val ∨ i.val+2=j.val+g := by
    rcases lt_or_gt_of_ne (show i.val≠j.val from fun h => ne (Fin.ext h)) with a|a
    · have t:=gap x i j a (mem_filter.mp hi).2 (mem_filter.mp hj).2
      tauto
    have t:=gap x j i a (mem_filter.mp hj).2 (mem_filter.mp hi).2
    tauto
  have few (x : I) : (N x).card≤2 := by
    by_cases h : 1<(N x).card
    · obtain ⟨i,hi,j,hj,ij⟩:=one_lt_card.mp h
      have sub : N x ⊆ {i,j} := by
        intro t ht
        simp only [mem_insert,mem_singleton]
        by_contra! no
        have u:=shape x i j hi hj ij
        have p:=shape x t i ht hi no.1
        have q:=shape x t j ht hj no.2
        omega
      exact (card_le_card sub).trans card_le_two
    omega
  let outsiders := (univ.image f)ᶜ
  let seen:=outsiders.biUnion N
  have seenBound : seen.card≤(Fintype.card I-g)*2 := by
    have h:=(card_biUnion_le (s:=outsiders) (t:=N)).trans
      (sum_le_sum (s:=outsiders) (fun x _ => few x))
    have s : outsiders.card=Fintype.card I-g := by
      rw [show outsiders = (univ.image f)ᶜ from rfl,card_compl,card_image_of_injective _ fi,
        card_univ,Fintype.card_fin]
    rw [sum_const,smul_eq_mul,s] at h
    exact h
  have twin : ∃ i : Fin g,i∉seen ∧ i+1∉seen := by
    by_contra! no
    have sub : seenᶜ.image (fun i => i+1)⊆seen := by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      exact no _ (mem_compl.mp hi)
    have h:=card_le_card sub
    rw [card_image_of_injective _ (fun _ _ w => add_right_cancel w),
      card_compl,Fintype.card_fin] at h
    omega
  have degree (i : Fin g) (bare : i∉seen) (t : I) (h : R (f i) t) :
      ∃ j, f j=t ∧ (i+1=j ∨ j+1=i) := by
    have inside : t∈univ.image f := by
      by_contra no
      exact bare (mem_biUnion.mpr ⟨t,mem_compl.mpr no,mem_filter.mpr ⟨mem_univ _,sym _ _ h⟩⟩)
    obtain ⟨j,_,rfl⟩:=mem_image.mp inside
    exact ⟨j,rfl,chord _ _ h⟩
  obtain ⟨i,hi,hj⟩:=twin
  refine ⟨f i,f (i+1),fun eq => ?_,adjacent i,⟨f (i-1),?_⟩,⟨f (i+1+1),?_⟩⟩
  · have eq':=fi eq
    have h:=PrimeOrder.inc (by omega) i
    rw [←eq'] at h
    omega
  · intro t h
    obtain ⟨j,rfl,eq|eq⟩:=degree i hi t h
    · exact Or.inl (congrArg f eq.symm)
    · exact Or.inr (congrArg f (eq_sub_of_add_eq eq))
  · intro t h
    obtain ⟨j,rfl,eq|eq⟩:=degree (i+1) hj t h
    · exact Or.inr (congrArg f eq.symm)
    · exact Or.inl (congrArg f (add_right_cancel eq))
end LongReturns.Window55

namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

def Bicolour (R : I→I→Prop) (U : Finset I) :=
  ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,R i j → col i≠col j

open scoped Classical in
noncomputable def hood (R : I→I→Prop) (U : Finset I) (i : I) := U.filter (R i)

theorem degreeTwo (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (r : ℕ) (lo : 5≤r) (uc : U.card=r)
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V)
    (fail : ¬Bicolour R U) (x : I) (hx : x∈U) :
    (hood R U x).card=2 := by
  classical
  let g : Fin r ≃ U := (Fintype.equivFinOfCardEq (α:=U) (by simpa using uc)).symm
  let S (i j : Fin r) := R (g i).val (g j).val
  have ss (i j) (h : S i j) : S j i:=sym _ _ h
  have tiny (X : Finset (Fin r)) (n : X.card<r) : Bicolour S X := by
    let Y:=X.image (fun i => (g i).val)
    have sub : Y⊆U:=image_subset_iff.mpr (fun i _ => (g i).property)
    obtain ⟨col,ok⟩:=small Y sub (lt_of_le_of_lt card_image_le n)
    exact ⟨fun i => col (g i).val,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩
  have full : ¬∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j := by
    rintro ⟨col,ok⟩
    apply fail
    refine ⟨fun y => if h : y∈U then col (g.symm ⟨y,h⟩) else 0,?_⟩
    intro i hi j hj edge
    simp only [dif_pos hi,dif_pos hj]
    apply ok
    simpa [S] using edge
  obtain ⟨f,step,back⟩:=rigid S S ss ss (fun _ _ => id) tiny full
  let a:=f.trans g
  obtain ⟨i,h⟩:=a.surjective ⟨x,hx⟩
  have xi : (a i).val=x := congrArg Subtype.val h
  have edges (j : Fin r) : R x (a j).val ↔ Adj i j := by
    rw [←xi]
    exact ⟨back i j,step i j⟩
  let p : Fin r:=⟨if i.val=0 then r-1 else i.val-1,by split <;> omega⟩
  let q : Fin r:=⟨if i.val+1=r then 0 else i.val+1,by split <;> omega⟩
  have neq : (a p).val≠(a q).val := by
    intro eq
    have he : p.val=q.val:=congrArg Fin.val (a.injective (Subtype.ext eq))
    simp only [p,q] at he
    split_ifs at he <;> omega
  have which (j : Fin r) : Adj i j ↔ j=p ∨ j=q := by
    simp only [Adj,Fin.ext_iff,p,q]
    split_ifs <;> omega
  have pair : hood R U x={(a p).val,(a q).val} := by
    ext z
    by_cases hz : z∈U
    · obtain ⟨j,hj⟩:=a.surjective ⟨z,hz⟩
      have zj : (a j).val=z := congrArg Subtype.val hj
      have test (b : Fin r) : z=(a b).val ↔ j=b :=
        ⟨fun eq => a.injective (Subtype.ext (zj.trans eq)),fun eq => by rw [←eq,zj]⟩
      have check : R x z ↔ j=p ∨ j=q:=by rw [←zj,edges,which]
      simp only [hood,mem_filter,hz,true_and,mem_insert,mem_singleton,test,check]
    · have out (j : Fin r) : z≠(a j).val := fun eq => hz (eq ▸ (a j).property)
      simp [hood,hz,out]
  rw [pair,card_pair neq]
end LongReturns.TightOdd

namespace LongReturns.OrbitFee
open Finset ChromaticFive SplitWindow
variable {α Q I : Type} [Fintype Q]
end LongReturns.OrbitFee

namespace LongReturns.TightOdd
open Finset OddCycle ChromaticFive
variable {α Q I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem obstruction (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (g : ℕ) (short : ∀ m,m<g → ¬ClosedOdd R m) (Y : Finset I)
    (size : Y.card≤g) (fail : ¬Bicolour R Y) : ClosedOdd R g := by
  classical
  let E (i j : Y) := R i.val j.val
  have ex : ∃ n,ClosedOdd E n := by
    by_contra none
    obtain ⟨col,ok⟩:=color E (fun _ _ h => sym _ _ h) (fun n h => none ⟨n,h⟩)
    apply fail
    refine ⟨fun i => if h : i∈Y then col ⟨i,h⟩ else 0,?_⟩
    intro i hi j hj h
    simp only [dif_pos hi,dif_pos hj]
    exact ok _ _ h
  let n:=Nat.find ex
  have odd : ClosedOdd E n:=Nat.find_spec ex
  obtain ⟨f,endp,adj,inj⟩:=simple E n odd (fun _ h => Nat.find_min ex h)
  have count : n≤Y.card := by simpa using Fintype.card_le_of_injective _ inj
  have p : ClosedOdd R n:=⟨odd.1,_,fun t => (f t).val,rfl,congrArg Subtype.val endp,adj⟩
  rcases lt_or_eq_of_le (count.trans size) with h|h
  · exact (short n h p).elim
  · rwa [h] at p

theorem bareWeight (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (g : ℕ) (large : 7≤g) (size : 4*(Fintype.card I-g)<g)
    (small : ∀ X : Finset I,X.card<g → Bicolour R X)
    (ne : Nonempty I) :
    ∃ f : I→ℚ,(∃ i,f i≠0) ∧ ∀ X : Finset I,X.card≤g → ¬Bicolour R X → ∑ i∈X,f i=0 := by
  classical
  have short := noShort R (r:=g) small
  by_cases cyc : ClosedOdd R g
  · obtain ⟨x,y,xy,_,left,right⟩:=Window55.bareGeneral g large size R sym short cyc
    let f (z : I) : ℚ := (if z=x then 1 else 0) - (if z=y then 1 else 0)
    refine ⟨f,⟨x,by simp [f,xy]⟩,?_⟩
    intro X xc bad
    have eq : X.card=g := le_antisymm xc (by by_contra! lt;exact bad (small X lt))
    have force (p q : I) (cond : ∃ z,∀ t,R p t → t=q ∨ t=z) (px : p∈X) : q∈X := by
      by_contra out
      obtain ⟨z,nbr⟩:=cond
      have sz:=degreeTwo R sym X g (by omega) eq (fun V _ => small V) bad p px
      have less : hood R X p⊆{z} := by
        intro t ht
        obtain ⟨a,b⟩:=mem_filter.mp ht
        exact mem_singleton.mpr ((nbr t b).resolve_left (fun e => out (e ▸ a)))
      have :=card_le_card less
      rw [card_singleton,sz] at this
      omega
    have both : x∈X ↔ y∈X:=⟨force x y left,force y x right⟩
    simp [f,sum_sub_distrib,both]
  obtain ⟨i⟩:=ne
  exact ⟨fun _ => 1,⟨i,one_ne_zero⟩,fun X xc bad => (cyc (obstruction R sym g short X xc bad)).elim⟩

variable [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1000000 in
theorem through (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (u : List α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.evalFrom q u=e (c q))
    (g : ℕ) (large : 7≤g) (odd : g%2=1) (size : 4*(Fintype.card I-g)<g)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-1)) := by
  classical
  let R (i j : I) := ¬Cheap M B (e i) (e j)
  have small (Y : Finset I) (yc : Y.card<g) : Bicolour R Y := by
    obtain ⟨col,ok⟩:=pull M e _ _ paint Y (by omega)
    exact ⟨col,fun i hi j hj h eq => h (ok i hi j hj eq)⟩
  obtain ⟨f,⟨i,hi⟩,zero⟩:=bareWeight R (fun _ _ h p => h p.symm) g large size small ⟨c M.start⟩
  obtain ⟨q,rfl⟩:=onto i
  let S (x y : Q):= ¬Cheap M (B+u.length+(Fintype.card Q-1)) x y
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
  obtain ⟨v,vl,avoid⟩:=SplitWindow.breakAt g (by omega) M hs (f ∘ c)
    (fun i => (idx i).val) reach q hi
  let b (x : Q) := c (M.evalFrom x v)
  let p (i : Fin g):=b (idx i).val
  let Z:=univ.image p
  have zc : Z.card≤g:=card_image_le.trans (by simp)
  have colorZ : Bicolour R Z := by
    by_contra bad
    have full : Z.card=g := le_antisymm zc (by by_contra! lt;exact bad (small Z lt))
    have inj : Set.InjOn p (univ : Finset (Fin g)) :=
      injOn_of_card_image_eq (by change Z.card=_;simpa using full)
    have z:=zero Z zc bad
    unfold Z at z
    rw [sum_image inj] at z
    exact avoid z
  obtain ⟨col,ok⟩:=colorZ
  have mem (x : Q) (hx : x∈Y) : b x∈Z :=
    mem_image.mpr ⟨idx.symm ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  refine ⟨col ∘ b,?_⟩
  intro x hx y hy h
  apply ok _ (mem x hx) _ (mem y hy)
  rintro ⟨w,wl,act⟩
  exact h ⟨v++u++w,by simp only [List.length_append];omega,by
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,b] using act⟩

theorem escape (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (u : List α) (g : ℕ) (large : 7≤g) (odd : g%2=1)
    (size : 4*((univ.image (fun q => M.evalFrom q u)).card-g)<g)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-1)) := by
  let X:=univ.image (fun q => M.evalFrom q u)
  let c (q : Q) : X := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,h⟩:=mem_image.mp i.property
    exact ⟨q,Subtype.ext h⟩
  exact through M hs reach u Subtype.val c onto (fun _ => rfl) g large odd
    (by rw [Fintype.card_coe];exact size) B paint

end LongReturns.TightOdd

namespace LongReturns.AffinePrices
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOddAffinePrices (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

theorem payRank (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (r B : ℕ) (ge : r≤Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤r) (paint : Paint M id r B) :
    PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  exact pay M hs e c u entry _ (pull M e _ _ paint)
set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+519≤49*b.length+37*u10.length+85*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOddAffinePrices M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOddAffinePrices M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOddAffinePrices M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOddAffinePrices M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOddAffinePrices M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOddAffinePrices M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOddAffinePrices M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOddAffinePrices M 3 _ p3 u3 r3
  have small:=TightOdd.escape M hs reach b 9 (by decide) (by decide) (by omega) _
    (eightPaint M _ _ _ p3 p5 p7)
  have p2:=payRank M hs u10 10 _ (by omega) r10 small
  obtain ⟨w,wl,hw⟩:=advanceOddAffinePrices M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩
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
open NearWindow SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOddOrbitMiddle (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem orbitMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+2285≤441*Fintype.card Q := by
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
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 10 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤9 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 10 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p10 : PairIn M 10 (d+n-7) :=
    SplitWindow.relax (start M hs u 10 (by decide) (by omega) ru) (by omega)
  have p9 : PairIn M 9 (d+2*n-14) :=
    SplitWindow.relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];omega)
  have finish (Z P : ℕ) (zbig : 3*n≤Z) (pbig : 2*n≤P)
      (u8 : List α) (l8 : u8.length≤Z) (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8)
      (p8 : PairIn M 8 P)
      (budget : 5*(6*Z+11*P+4*d+23*n+3*(k+1))+2135≤441*n) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+2285≤441*n := by
    obtain ⟨u7,l7,r7⟩:=advanceOddOrbitMiddle M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      SplitWindow.relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];omega)
    obtain ⟨u6,l6,r6⟩:=advanceOddOrbitMiddle M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      SplitWindow.relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];omega)
    obtain ⟨u5,l5,r5⟩:=advanceOddOrbitMiddle M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      SplitWindow.relax (reuse M hs u 5 10 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) ru _ p6) (by omega)
    obtain ⟨u4,l4,r4⟩:=advanceOddOrbitMiddle M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+4*n+d+Z-4) :=
      SplitWindow.relax (reuse M hs u8 4 8 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r8 _ p5) (by omega)
    obtain ⟨u3,l3,r3⟩:=advanceOddOrbitMiddle M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (3*P+6*n+d+2*Z-8) :=
      SplitWindow.relax (reuse M hs u6 3 6 1 (by decide) (by omega)
        (by decide) (by decide) (by decide) r6 _ p4) (by omega)
    have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
        t+s≤2*(3*P+6*n+d+2*Z-8)+3*(k+1)+n := by
      by_cases tr : Trans M e c k
      · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by omega⟩
      have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];omega) good
      exact lastPrices M hs reach a e c ei onto entry k good tr two
        u ru (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
    obtain ⟨t,s,h3,h2,ts⟩:=prices
    obtain ⟨u2,l2,r2⟩:=advanceOddOrbitMiddle M 3 _ h3 u3 r3
    obtain ⟨w,wl,hw⟩:=advanceOddOrbitMiddle M 2 _ h2 u2 r2
    exact ⟨w,sync_of_one M hw,by omega⟩
  by_cases early : 35*d+105≤14*n
  · obtain ⟨u9,l9,r9⟩:=advanceOddOrbitMiddle M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=advanceOddOrbitMiddle M 9 _ p9 u9 r9
    have p8 := reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p9
    exact finish (3*d+3*n-19) (d+3*n-19) (by omega) (by omega)
      u8 (by omega) r8 (SplitWindow.relax p8 (by rw [List.length_singleton];omega)) (by omega)
  let m:=d-1
  let j:=n-10-2*m
  let A:=2*d+k+2
  let C:=4*n-4*d-29
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j k m A C
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases one with small|large
  · obtain ⟨y,yl,ry⟩:=keep _ small
    have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto A small
    have q:=reuse M hs [a] 8 11 6 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
    refine finish (d+2*A+n-5) (A+2*n-12) (by omega) (by omega)
      (y++t) ?_ ?_ (SplitWindow.relax q ?_) (by omega)
    · simp at tl ⊢;omega
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp;omega
  · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first large
    have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto C large
    exact finish (2*d+n+C-5) (C+n-5) (by omega) (by omega)
      z (by omega) red (SplitWindow.relax p (by simp;omega)) (by omega)

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

set_option maxHeartbeats 1000000 in
theorem pivotSmall {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cop : Nat.Coprime A.card B.card) (bound : A.card*B.card≤8)
    (sc : C.card≤8) (sd : D.card≤8)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ac : Disjoint A C) (bc : Disjoint B C)
    (cap : R+7*(l+1)≤T)
    (cross : ∀ U : Finset I,U.Nonempty → U≠univ → ∃ i∈U,∃ j∉U,Blocked M e T i j)
    (hit : ∃ i∈A,∃ j∈B,Blocked M e T i j) :
    ∃ t,∀ i,WithinThree M e R t i := by
  obtain ⟨x,hx,y,hy,h⟩:=hit
  have cost (U : Finset I) (ub : U.card≤8) : R+(U.card-1)*(l+1)≤T :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans cap
  have ab (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
    obtain ⟨w,wl,wx,wy⟩:=productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
    have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans cap) wl h
    rw [wx,wy] at p
    exact p
  have leaves (U : Finset I) (cu : Cell M e c l U) (ub : U.card≤8) :
      ∀ i∈U,∃ j∉U,Blocked M e R i j := by
    obtain ⟨u,hu,v,hv,d⟩:=cross U cu.1 cu.2.1
    exact outsideSpread entry cu (cost U ub) hu hv d
  have proper : A∪B≠univ := by
    obtain ⟨t,ht⟩:=cc.1
    intro eq
    rcases mem_union.mp (show t∈A∪B from eq ▸ mem_univ _) with u|v
    · exact disjoint_left.mp ac u ht
    · exact disjoint_left.mp bc v ht
  obtain ⟨u,hu,v,hv,d⟩:=cross (A∪B) ⟨x,mem_union_left _ hx⟩ proper
  have alt : v∈C ∨ v∈D := by
    have q:=cover v
    simp only [mem_union] at hv
    tauto
  have center : ∃ t,∀ i,WithinThree M e R t i := by
    rcases mem_union.mp hu with ha|hb <;> rcases alt with hc|hd
    · exact attachLeaves B A C D cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cc ca (cost C sc) hc ha d.rev) (leaves D cd sd)
    · exact attachLeaves B A D C cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cd ca (cost D sd) hd ha d.rev) (leaves C cc sc)
    · exact attachLeaves A B C D ca.1 cb.1 cover ab
        (spread entry cc cb (cost C sc) hc hb d.rev) (leaves D cd sd)
    · exact attachLeaves A B D C ca.1 cb.1 (fun i => by have := cover i;tauto) ab
        (spread entry cd cb (cost D sd) hd hb d.rev) (leaves C cc sc)
  exact center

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

set_option maxHeartbeats 1600000 in
private theorem select (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (size : a+b+c+d=11) :
    Pivot a b c d ∨ Pivot b a c d ∨ Pivot c a b d ∨ Pivot d a b c := by
  by_cases xa : a=1
  · left;left; omega
  by_cases xb : b=1
  · right;left;left;omega
  by_cases xc : c=1
  · right;right;left;left;omega
  by_cases xd : d=1
  · right;right;right;left;omega
  have rule (p q r s : ℕ) (pu : 2≤p) (qu : 2≤q) (ru : 2≤r) (su : 2 ≤ s)
      (n : p+q+r+s=11) (x : p%2≠q%2) (y : p%2≠r%2) (z : p%2≠s%2) :
      Pivot p q r s := by
    by_cases b2 : p=2
    · right;left;omega
    by_cases b5 : p=5
    · right;right;right;right;right;omega
    have s3 : p=3:=by omega
    by_cases b4 : q=4
    · right;right;right;left;omega
    by_cases c4 : r=4
    · right;right;left;omega
    right;right;right;right;left;omega
  have single : (a%2≠b%2 ∧ a%2≠c%2 ∧ a%2≠d%2) ∨
      (b%2≠a%2 ∧ b%2≠c%2 ∧ b%2≠d%2) ∨
      (c%2≠a%2 ∧ c%2≠b%2 ∧ c%2≠d%2) ∨
      (d%2≠a%2 ∧ d%2≠b%2 ∧ d%2≠c%2) := by omega
  rcases single with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)
  · exact Or.inr (Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r))
  · exact Or.inr (Or.inr (Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)))
  · exact Or.inr (Or.inr (Or.inr (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)))

private theorem chooseCost {a b c d : ℕ} (p : Pivot a b c d) :
    Costs7 a b c d ∧ Costs7 a c b d ∧ Costs7 a d b c := by
  rcases p with ⟨rfl,hb,hc,hd⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨Or.inl ⟨by simp,by simpa using hb,hc,hd⟩,Or.inl ⟨by simp,by simpa using hc,hb,hd⟩,
      Or.inl ⟨by simp,by simpa using hd,hb,hc⟩⟩
  all_goals unfold Costs7;decide

private def Found7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (R : I → I → Prop) : Prop :=
  ∃ A B C D : Finset I, Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧
      Costs7 A.card B.card C.card D.card ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A C ∧ Disjoint B C

private theorem first7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (bd : Disjoint B D)
    (R : I → I → Prop)
    (cut : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j)
    (p : Pivot A.card B.card C.card D.card) : Found7 M e c l R := by
  have good:=chooseCost p
  obtain ⟨i,hi,j,hj,r⟩:=cut _ ca.1 ca.2.1
  rcases (cover j).resolve_left hj with b|z|d
  · exact ⟨A,B,C,D,ca,cb,cc,cd,cover,good.1,⟨i,hi,j,b,r⟩,ac,bc⟩
  · exact ⟨A,C,B,D,ca,cc,cb,cd,fun x => by have := cover x;tauto,
      good.2.1,⟨i,hi,j,z,r⟩,ab,bc.symm⟩
  · exact ⟨A,D,B,C,ca,cd,cb,cc,fun x => by have := cover x;tauto,
      good.2.2,⟨i,hi,j,d,r⟩,ab,bd.symm⟩

theorem reorder7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) (total : A.card+B.card+C.card+D.card=11)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (_cd' : Disjoint C D)
    (R : I → I → Prop)
    (cut : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j) :
    ∃ A B C D : Finset I, Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧
      Costs7 A.card B.card C.card D.card ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A C ∧ Disjoint B C := by
  rcases select _ _ _ _ (card_pos.mpr ca.1) (card_pos.mpr cb.1)
    (card_pos.mpr cc.1) (card_pos.mpr cd.1) total with p|p|p|p
  · exact first7 M e c l A B C D ca cb cc cd cover ab ac bc bd R cut p
  · exact first7 M e c l B A C D cb ca cc cd (fun x => by have := cover x;tauto)
      ab.symm bc ac ad R cut p
  · exact first7 M e c l C A B D cc ca cb cd (fun x => by have := cover x;tauto)
      ac.symm bc.symm ab ad R cut p
  · exact first7 M e c l D A B C cd ca cb cc (fun x => by have := cover x;tauto)
      ad.symm bd.symm ab ac R cut p

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

theorem eightEdges {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (cop : Nat.Coprime U.card V.card)
    (size : 8≤U.card*V.card) (cost : R+7*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    8≤((U ×ˢ V).filter fun z => Blocked M e R z.1 z.2).card := by
  let D:=action M e c l
  let A : DFA (Letter α l) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(x,y),Set.univ⟩
  let E:=(U ×ˢ V).filter fun z => Blocked M e R z.1 z.2
  have act (w : List (Letter α l)) :
      A.evalFrom (x,y) w=(D.evalFrom x w,D.evalFrom y w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih]
      rfl
  change 8≤E.card
  by_contra! few
  have missing : ¬(U ×ˢ V)⊆E := by
    intro sub
    have le:=card_le_card sub
    rw [card_product] at le
    omega
  obtain ⟨⟨i,j⟩,ij,off⟩:=not_subset.mp missing
  obtain ⟨iu,jv⟩:=mem_product.mp ij
  obtain ⟨v,_,vx,vy⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 x hx y hy i iu j jv
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit A (x,y) E ⟨v,by rw [act,vx,vy];exact off⟩
  rw [act] at out
  exact out (mem_filter.mpr ⟨mem_product.mpr ⟨cellWord cu x hx w,cellWord cv y hy w⟩,
    pushHard entry cost (show w.length≤7 by omega) h⟩)

theorem sumRows {M : DFA α Q} {e : I→Q} (R : ℕ) (U V : Finset I) :
    ((U ×ˢ V).filter fun z => Blocked M e R z.1 z.2).card =
      ∑ x∈U,(V.filter (Blocked M e R x)).card := by
  rw [card_eq_sum_ones,sum_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_eq_sum_ones,sum_filter]

theorem threeNear {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (us : U.card=3) (vs : V.card=4)
    (cost : R+7*(l+1)≤T) {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    ∃ i∈U,3≤(V.filter (Blocked M e R i)).card := by
  have b:=eightEdges entry perm cu cv (by rw [us,vs];decide) (by rw [us,vs];decide)
    cost hx hy h
  rw [sumRows] at b
  by_contra! fail
  have le : (∑ i∈U,(V.filter (Blocked M e R i)).card)≤∑ _i∈U,(2:ℕ) :=
    sum_le_sum fun i hi => Nat.le_of_lt_succ (fail i hi)
  rw [sum_const,smul_eq_mul,us] at le
  omega

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

private theorem share {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U B : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cb : Cell M e c l B) (us : U.card≤3) (bs : B.card=4)
    (cost : R+7*(l+1)≤T) {x y t : I} (hx : x∈U) (hy : y∈B) (h : Blocked M e T x y)
    (near : 3≤(B.filter (Blocked M e R t)).card) :
    ∀ i∈U,∃ j, Blocked M e R i j ∧ Blocked M e R j t := by
  let S:=R+2*(l+1)
  let F:=B.filter (Blocked M e R t)
  have all:=spread entry cb cu (show S+(B.card-1)*(l+1)≤T by rw [bs];unfold S;omega) hy hx h.rev
  have pick (j : B) : ∃ i : U, Blocked M e S i.val j.val := by
    obtain ⟨i,iu,edge⟩:=all _ j.property
    exact ⟨⟨i,iu⟩,edge.rev⟩
  choose f hit using pick
  have repeatEdge : ∃ j k : B,f j=f k ∧ j≠k := by
    by_contra! sep
    have sz:=Fintype.card_le_of_injective f (fun i j eq => sep i j eq)
    rw [Fintype.card_coe,Fintype.card_coe] at sz
    omega
  obtain ⟨j,k,eq,ne⟩:=repeatEdge
  have edge:=hit k
  rw [←eq] at edge
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 (f j).val (f j).property i hi
  obtain ⟨w,out,wl⟩:=LongReturns.short_exit D (f j).val (U.erase i)
    ⟨v,by change (action M e c l).evalFrom _ v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have land : (action M e c l).evalFrom (f j).val w=i := by
    by_contra diff
    exact out (mem_erase.mpr ⟨diff,cellWord cu _ (f j).property w⟩)
  have both (q : B) (ed : Blocked M e S (f j).val q.val) : Blocked M e R i (D.evalFrom q.val w) := by
    have h' := pushHard entry (show R+2*(l+1)≤S by exact le_rfl) (show w.length≤2 by omega) ed
    rw [land] at h'
    exact h'
  have fresh : D.evalFrom j.val w∈F ∨ D.evalFrom k.val w∈F := by
    by_contra! no
    have p : ({D.evalFrom j.val w,D.evalFrom k.val w} : Finset I)⊆B\F :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨cellWord cb _ j.property w,no.1⟩,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨cellWord cb _ k.property w,no.2⟩)⟩
    have diff : D.evalFrom j.val w≠D.evalFrom k.val w := by
      obtain ⟨g,ge⟩:=GenericHoles.eval_perm D (fun b => perm b.val b.property) w
      rw [ge,ge]
      exact fun h => ne (Subtype.ext (g.injective h))
    have z:=card_le_card p
    rw [card_pair diff,card_sdiff_of_subset (show F⊆B from filter_subset _ _)] at z
    unfold F at z
    omega
  rcases fresh with m|m
  · exact ⟨_,both j (hit j),(mem_filter.mp m).2.rev⟩
  · exact ⟨_,both k edge,(mem_filter.mp m).2.rev⟩

set_option maxHeartbeats 2000000 in
theorem pivot34 {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (sa : A.card=3) (sb : B.card=4) (sc : C.card=2) (sd : D.card=2)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ac : Disjoint A C) (bc : Disjoint B C) (cost : R+7*(l+1)≤T)
    (cross : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,Blocked M e T i j)
    (h : ∃ i∈A,∃ j∈B,Blocked M e T i j) : ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨x,hx,y,hy,edge⟩:=h
  obtain ⟨t,ht,near⟩:=threeNear entry perm ca cb sa sb cost hx hy edge
  let TwoSteps (i : I):= ∃ j,Blocked M e R i j ∧ Blocked M e R j t
  let Close (i : I):= Blocked M e R i t ∨ TwoSteps i
  have onA:=share entry perm ca cb sa.le sb cost hx hy edge near
  have onB (i) (hi : i∈B) : WithinThree M e R t i := by
    obtain ⟨j,hj,d⟩:=spread entry cb ca (show R+(B.card-1)*(l+1)≤T by rw [sb];omega) hy hx edge.rev i hi
    obtain ⟨z,m,n⟩:=onA j hj
    exact Or.inr ⟨j,z,d,m,n⟩
  have close (U : Finset I) (cu : Cell M e c l U) (su : U.card=2)
      (f : ∃ i∈U,∃ j∈A∪B,Blocked M e T i j) : ∀ i∈U,Close i := by
    obtain ⟨p,hp,q,hq,d⟩:=f
    rcases mem_union.mp hq with qa|qb
    · intro i hi
      obtain ⟨w,wl,wp,wq⟩:=productOrbit (action M e c l) U A (by rw [su,sa];decide)
        (fun g => perm g.val g.property) (cellStep cu) (cellStep ca) cu.2.2.2 ca.2.2.2 p hp q qa i hi t ht
      have z:=pushHard entry (show R+(U.card*A.card-1)*(l+1)≤T by rw [su,sa];omega) wl d
      rw [wp,wq] at z
      exact Or.inl z
    exact fun i hi => Or.inr (share entry perm cu cb (by omega) sb cost hp qb d near i hi)
  have mid : A∪B≠univ := by
    obtain ⟨i,hi⟩:=cc.1
    intro eq
    rcases mem_union.mp (show i∈A∪B from eq ▸ mem_univ _) with m|m
    · exact disjoint_left.mp ac m hi
    · exact disjoint_left.mp bc m hi
  obtain ⟨u,hu,v,hv,f⟩:=cross (A∪B) ⟨x,mem_union_left _ hx⟩ mid
  have outside (U V : Finset I) (cu : Cell M e c l U) (cv : Cell M e c l V)
      (su : U.card=2) (sv : V.card=2)
      (all : ∀ i,i∈A ∨ i∈B ∨ i∈U ∨ i∈V) (vu : v∈U) :
      ∀ i,WithinThree M e R t i := by
    have uc:=close U cu su ⟨v,vu,u,hu,f.rev⟩
    have pad (i) (z : Close i) : WithinThree M e R t i := by
      rcases z with m|m
      · exact Or.inr ⟨t,i,m,m.rev,m⟩
      · exact Or.inl m
    intro i
    rcases all i with m|m|m|m
    · exact Or.inl (onA i m)
    · exact onB i m
    · exact pad i (uc i m)
    obtain ⟨p,hp,q,hq,d⟩:=cross V cv.1 cv.2.1
    by_cases meet : q∈A∪B
    · exact pad i (close V cv sv ⟨p,hp,q,meet,d⟩ i m)
    have qu : q∈U := by
      have := all q
      simp only [mem_union] at meet
      tauto
    obtain ⟨j,hj,g⟩:=spread entry cv cu (show R+(V.card-1)*(l+1)≤T by rw [sv];omega) hp qu d i m
    rcases uc j hj with z|⟨s,r,b⟩
    · exact Or.inl ⟨j,g,z⟩
    · exact Or.inr ⟨j,s,g,r,b⟩
  have alt : v∈C ∨ v∈D := by
    have:=cover v
    simp only [mem_union] at hv
    tauto
  refine ⟨t,?_⟩
  rcases alt with m|m
  · exact outside C D cc cd sc sd cover m
  · exact outside D C cd cc sd sc (fun i => by have:=cover i;tauto) m
end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

private theorem stars {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X A : Finset I) (cx : Cell M e c l X) (ca : Cell M e c l A)
    (sx : X.card=5) (sa : A.card=2) (cost : R+7*(l+1)≤T)
    (h : ∃ i∈X,∃ j∈A,Blocked M e T i j) :
    ∃ H : Finset I,H⊆X ∧ 3≤H.card ∧ ∀ x∈H,∀ i∈A,Blocked M e R i x := by
  obtain ⟨x,hx,y,hy,edge⟩:=h
  have b:=eightEdges entry perm cx ca (by rw [sx,sa];decide) (by rw [sx,sa];decide)
    cost hx hy edge
  rw [sumRows] at b
  let H:=X.filter fun u => ∀ i∈A,Blocked M e R i u
  have bound (u : I) (hu : u∈X) :
      (A.filter (Blocked M e R u)).card ≤ (if u∈H then 1 else 0) + 1 := by
    have sub:=filter_subset (Blocked M e R u) A
    have lim:=card_le_card sub
    split
    · omega
    · rename_i miss
      by_contra! two
      have eq:=eq_of_subset_of_card_le sub (by omega)
      apply miss
      refine mem_filter.mpr ⟨hu,?_⟩
      intro i hi
      have z : i∈A.filter (Blocked M e R u) := by rw [eq];exact hi
      exact (mem_filter.mp z).2.rev
  have add:=sum_le_sum bound
  have he : X.filter (fun u => u∈H) = H := by ext i;simp [H]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at add
  exact ⟨H,filter_subset _ _,by omega,fun _ hu => (mem_filter.mp hu).2⟩

private theorem finish52 {M : DFA α Q} {e : I→Q} {R : ℕ}
    (X A C D : Finset I) (cover : ∀ i,i∈X ∨ i∈A ∨ i∈C ∨ i∈D)
    (xa : ∀ i∈X,∃ j∈A,Blocked M e R i j)
    (t : I) (at' : ∀ i∈A,Blocked M e R i t)
    (ct : ∀ i∈C,Blocked M e R i t ∨ ∃ j,Blocked M e R i j ∧ Blocked M e R j t)
    (leaves : ∀ i∈D,∃ j∉D,Blocked M e R i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  have near (i : I) (hi : i∉D) : Blocked M e R i t ∨ ∃ j,Blocked M e R i j ∧ Blocked M e R j t := by
    rcases cover i with a|a|a|a
    · obtain ⟨j,hj,b⟩:=xa i a
      exact Or.inr ⟨j,b,at' j hj⟩
    · exact Or.inl (at' i a)
    · exact ct i a
    · exact (hi a).elim
  refine ⟨t,?_⟩
  intro i
  by_cases hd : i∈D
  · obtain ⟨j,hj,ij⟩:=leaves i hd
    rcases near j hj with jx|⟨z,jz,zx⟩
    · exact Or.inl ⟨j,ij,jx⟩
    · exact Or.inr ⟨j,z,ij,jz,zx⟩
  rcases near i hd with ix|ix
  · exact Or.inr ⟨t,i,ix,ix.rev,ix⟩
  exact Or.inl ix

theorem pivot52 {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X A C D : Finset I) (cx : Cell M e c l X) (ca : Cell M e c l A)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (sx : X.card=5) (sa : A.card=2) (sc : C.card=2) (sd : D.card=2)
    (cover : ∀ i,i∈X ∨ i∈A ∨ i∈C ∨ i∈D)
    (xc : Disjoint X C) (ac : Disjoint A C)
    (cost : R+7*(l+1)≤T)
    (cross : ∀ U : Finset I,U.Nonempty → U≠univ → ∃ i∈U,∃ j∉U,Blocked M e T i j)
    (h : ∃ i∈X,∃ j∈A,Blocked M e T i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨H,sub,big,star⟩:=stars entry perm X A cx ca sx sa cost h
  obtain ⟨x,hx,y,hy,edge⟩:=h
  have xa:=spread entry cx ca (show R+(X.card-1)*(l+1)≤T by rw [sx];omega) hx hy edge
  have proper : X∪A≠univ := by
    obtain ⟨i,hi⟩:=cc.1
    intro eq
    rcases mem_union.mp (show i∈X∪A by rw [eq];exact mem_univ _) with u|u
    · exact disjoint_left.mp xc u hi
    · exact disjoint_left.mp ac u hi
  obtain ⟨u,hu,v,hv,uv⟩:=cross (X∪A) ⟨x,mem_union_left _ hx⟩ proper
  have next (V W : Finset I) (cv : Cell M e c l V) (cw : Cell M e c l W)
      (sv : V.card=2) (sw : W.card=2)
      (all : ∀ i,i∈X ∨ i∈A ∨ i∈V ∨ i∈W) (vv : v∈V) :
      ∃ t,∀ i,WithinThree M e R t i := by
    obtain ⟨b,hb,d,hd,bd⟩:=cross W cw.1 cw.2.1
    have leaves:=outsideSpread entry cw (show R+(W.card-1)*(l+1)≤T by rw [sw];omega) hb hd bd
    rcases mem_union.mp hu with ux|ua
    · obtain ⟨J,ss,jb,jstar⟩:=stars entry perm X V cx cv sx sv cost ⟨u,ux,v,vv,uv⟩
      have hit : (H∩J).Nonempty := by
        have top:=card_le_card (union_subset sub ss)
        have eq:=card_union_add_card_inter H J
        exact card_pos.mp (by omega)
      obtain ⟨t,ht⟩:=hit
      exact finish52 X A V W all xa t (star t (mem_inter.mp ht).1)
        (fun i hi => Or.inl (jstar t (mem_inter.mp ht).2 i hi)) leaves
    obtain ⟨t,ht⟩:=card_pos.mp (show 0<H.card by omega)
    have va:=spread entry cv ca (show R+(V.card-1)*(l+1)≤T by rw [sv];omega) vv ua uv.rev
    apply finish52 X A V W all xa t (star t ht) _ leaves
    intro i hi
    obtain ⟨j,hj,ij⟩:=va i hi
    exact Or.inr ⟨j,ij,star t ht j hj⟩
  have alt : v∈C ∨ v∈D := by
    have h:=cover v
    simp only [mem_union] at hv
    tauto
  rcases alt with z|z
  · exact next C D cc cd sc sd cover z
  exact next D C cd cc sd sc (fun i => by have := cover i;tauto) z

end LongReturns.Window55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fourSeven (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X Y Z W : Finset I) (cx : Cell M e c l X) (cy : Cell M e c l Y)
    (cz : Cell M e c l Z) (cw : Cell M e c l W)
    (all : ∀ i,i∈X ∨ i∈Y ∨ i∈Z ∨ i∈W) (total : X.card+Y.card+Z.card+W.card=11)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (xw : Disjoint X W)
    (yz : Disjoint Y Z) (yw : Disjoint Y W) (zw : Disjoint Z W)
    (P Q' E : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') (p7 : PairIn M 7 E) :
    PairIn M 2 (P+Q'+E+7*(l+1)+Fintype.card Q) := by
  let R:=P+Q'+E
  let T:=R+7*(l+1)
  have rt : R≤T:=Nat.le_add_right _ _
  have paint : OddCycle.Paint M e 8 R:=OddCycle.pull M e _ _ (OddCycle.eightPaint M P Q' E p3 p5 p7)
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt (fun U u => paint U (by omega)) fail
  obtain ⟨A,B,C,D,ca,cb,cc,cd,cover,shape,hit,ac,bc⟩:=
    reorder7 M e c l X Y Z W cx cy cz cw all total xy xz xw yz yw zw (Blocked M e T) cross
  have fee : R+7*(l+1)≤T:=le_rfl
  have center : ∃ t,∀ i,WithinThree M e R t i := by
    rcases shape with ⟨cop,bound,sc,sd⟩|⟨sa,sb,sc,sd⟩|⟨sa,sb,sc,sd⟩
    · exact pivotSmall entry perm A B C D ca cb cc cd cop bound sc sd cover ac bc fee cross hit
    · exact pivot34 entry perm A B C D ca cb cc cd sa sb sc sd cover ac bc fee cross hit
    · exact pivot52 entry perm A B C D ca cb cc cd sa sb sc sd cover ac bc fee cross hit
  obtain ⟨t,near⟩:=center
  exact fail (SplitWindow.relax (centerCost M hs reach a e c onto entry R paint t near)
    (Nat.add_le_add_right rt _))

end LongReturns.Window55

namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fourBudget (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 87≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/4+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+4*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+397≤36*v.length+84*Fintype.card Q+7*(l+1) := by
  let k:=v.length-1
  let E:=v.length+4*Fintype.card Q-22
  have bill : ∀ w : List α,w.length+375≤35*v.length+80*Fintype.card Q+(E+7*(l+1)) →
      w.length+397≤36*v.length+84*Fintype.card Q+7*(l+1) := by intro w h;omega
  have good : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u) :=
    fun u h => earlier u (by omega)
  suffices p : ¬Two M e c k k → ∀ P R : ℕ,PairIn M 3 P → PairIn M 5 R →
      PairIn M 7 E → PairIn M 2 (P+R+(E+7*(l+1))+Fintype.card Q) by
    obtain ⟨w,hw,wl⟩:=compactEleven M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      (E+7*(l+1)) (fun _ => p) (by omega)
    exact ⟨w,hw,bill w wl⟩
  intro multi P R p3 p5 p7
  rcases fourCellsAt M reach e c ei onto l k (by omega) small good multi with
    ⟨X,Y,_,xy,_,cells⟩|⟨A,B,C,D,ca,cb,cc,cd,cover,total,ab,ac,ad,bc,bd,dc⟩
  · obtain ⟨A,B,C,ca,cb,cc,cover,cop,limit⟩:=threeCellsOfPartition M e c k X Y xy cells
    exact SplitWindow.relax (triPrice M hs reach a e c onto entry k good A B C ca cb cc cover cop
      limit P R p3 p5) (by omega)
  · exact SplitWindow.relax (fourSeven M hs reach a e c onto entry l
      (fun u h => earlier u (by omega)) A B C D ca cb cc cd cover total ab ac ad bc bd dc
      P R E p3 p5 p7) (by omega)

set_option maxHeartbeats 1500000 in
theorem strongBelow91 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Window54.cap 90 (Fintype.card Q) := by
  by_cases top : 91≤Fintype.card Q
  · rw [Window54.cap,if_neg (by omega)]
    exact elevenFrom91 M hs a rank.le top
  have floor : (if Fintype.card Q<90 then 7920 else 7921+178*(Fintype.card Q-90))≤Window54.cap 90 (Fintype.card Q) := by
    split
    · rename_i h
      rw [Window54.cap,if_pos h];decide
    · exact line 90 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=AffinePrices.elevenTwo M hs reach ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤Window54.cap 90 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 80≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=orbitMiddle M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  have low : 87≤Fintype.card Q := by split at floor <;> omega
  by_cases three : (Fintype.card Q-11)/4+1<v.length
  · let l:=Fintype.card Q-11-3*(v.length-1)+1
    obtain ⟨z,hz,zl⟩:=withThree M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      l (by omega) (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-4*(v.length-1)+1
  have lk : l<v.length := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=fourBudget M hs a low reach e c ei onto entry v (by omega) bad earlier
    l lk (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom90 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 90≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 90 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongBelow91 D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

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

private theorem advanceOddElevenPalette (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (graph : Boundary) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+505≤47*b.length+36*u10.length+82*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOddElevenPalette M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOddElevenPalette M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOddElevenPalette M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOddElevenPalette M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOddElevenPalette M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOddElevenPalette M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOddElevenPalette M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOddElevenPalette M 3 _ p3 u3 r3
  have eight:=step M hs b 7 11 (by decide) (by decide) rank graph.1 _
    (sixPaint M _ _ p3 p5)
  have small:=step M hs b 9 11 (by decide) (by decide) rank graph.2 _ eight
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) r10 small
  obtain ⟨w,wl,hw⟩:=advanceOddElevenPalette M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Palette55

namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private abbrev Fits14 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤16) ∨ (a=3 ∧ b=5 ∧ c=3)

set_option maxHeartbeats 1500000 in
private theorem small14 (x y z : ℕ) (xp : 0<x) (yp : 0<y) (zp : 0<z) (total : x+y+z=11) :
    Fits14 x y z ∨ Fits14 x z y ∨ Fits14 y z x ∨ Fits14 y x z := by
  have t : ∀ i j : Fin 11, let a:=i.val;let b:=j.val;let c:=11-a-b
          0<a → 0<b → 0<c →
          Fits14 a b c ∨ Fits14 a c b ∨ Fits14 b c a ∨ Fits14 b a c := by decide
  have h:=t ⟨x,by omega⟩ ⟨y,by omega⟩
  dsimp only at h
  rw [show 11-x-y=z by omega] at h
  exact h xp yp zp

omit [Fintype Q] [DecidableEq Q] in
private theorem threeCells14OfPartition (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (X Y : Finset (Fin 11)) (sub : X⊂Y)
    (cells : ∀ U : Finset (Fin 11), U=X ∨ U=Y\X ∨ U=Yᶜ → Cell M e c l U) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits14 A.card B.card C.card := by
  have a:=cells X (Or.inl rfl)
  have b:=cells (Y\X) (Or.inr (Or.inl rfl))
  have d:=cells Yᶜ (Or.inr (Or.inr rfl))
  have all (i : Fin 11) : i∈X ∨ i∈Y\X ∨ i∈Yᶜ := by
    simp only [mem_sdiff,mem_compl]
    tauto
  have total : X.card+(Y\X).card+Yᶜ.card=11 := by
    rw [card_sdiff_of_subset sub.le,card_compl,Fintype.card_fin]
    have t:=card_le_card sub.le
    have u:=Y.card_le_univ
    rw [Fintype.card_fin] at u
    omega
  rcases small14 _ _ _ (card_pos.mpr a.1) (card_pos.mpr b.1) (card_pos.mpr d.1) total with h|h|h|h
  · exact ⟨X,Y\X,Yᶜ,a,b,d,all,h⟩
  · exact ⟨X,Yᶜ,Y\X,a,d,b,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,Yᶜ,X,b,d,a,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,X,Yᶜ,b,a,d,fun i => by have := all i;tauto,h⟩

private theorem threeCells14 (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits14 A.card B.card C.card := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk (by simpa using size) perm X Y xn xy yp xi yi
  exact threeCells14OfPartition M e c l X Y xy tight

set_option maxHeartbeats 1200000 in
private theorem triPrice14 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (bound : A.card*B.card+C.card≤16) (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') :
    PairIn M 2 (P+Q'+14*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let S:=R+(A.card*B.card-1)*(l+1)
  let T:=R+14*(l+1)
  have cp:=card_pos.mpr cc.1
  have dp:=Nat.mul_pos (card_pos.mpr ca.1) (card_pos.mpr cb.1)
  have st : S+(C.card-1)*(l+1)≤T := by
    unfold S T
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have rs : R≤S:=Nat.le_add_right _ _
  have rt : R≤T:=by omega
  have tt : S≤T:=by omega
  have ct : R+(C.card-1)*(l+1)≤T:=(Nat.add_le_add_right rs _).trans st
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  by_cases hit : ∃ x∈A,∃ y∈B,Blocked M e T x y
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
      obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
      have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from tt) wl ed
      rw [wx,wy] at p
      exact p
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint A B C cb.1 cover all ca' ca.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint B A C ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (all i hi j hj).rev) cb' cb.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h
  have low (x : I) (hx : x∈A) (y : I) (hy : y∈B) : Cheap M T (e x) (e y) := by
    by_contra no
    exact hit ⟨x,hx,y,hy,no⟩
  have ca' : ∀ z∈C,∃ i∈A,Blocked M e S z i := by
    obtain ⟨x,hx,z,hz,h⟩:=cross A ca.1 ca.2.1
    rcases cover z with az|bz|cz
    · exact (hz az).elim
    · exact (h (low _ hx _ bz)).elim
    · exact spread entry cc ca st cz hx h.rev
  have cb' : ∀ z∈C,∃ j∈B,Blocked M e S z j := by
    obtain ⟨y,hy,z,hz,h⟩:=cross B cb.1 cb.2.1
    rcases cover z with az|bz|cz
    · exact (h (low _ az _ hy).symm).elim
    · exact (hz bz).elim
    · exact spread entry cc cb st cz hy h.rev
  obtain ⟨z,hz⟩:=cc.1
  obtain ⟨x,hx,zx⟩:=ca' z hz
  obtain ⟨y,hy,zy⟩:=cb' z hz
  have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) :
      ∃ u, Blocked M e R i u ∧ Blocked M e R u j := by
    obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
    have fee : R+(A.card*B.card-1)*(l+1)≤S:=le_rfl
    have p:=pushHard entry fee wl zx.rev
    have q:=pushHard entry fee wl zy
    rw [wx] at p
    rw [wy] at q
    exact ⟨_,p,q⟩
  obtain ⟨left,right⟩:=indirectCliques rt paint A B C ca.1 cb.1 cover all
    (fun i hi => by obtain ⟨j,hj,h⟩:=ca' i hi;exact ⟨j,hj,h.down rs⟩)
    (fun i hi => by obtain ⟨j,hj,h⟩:=cb' i hi;exact ⟨j,hj,h.down rs⟩) low
  exact fail (finishCut M hs reach a e c onto entry T C left right)

set_option maxHeartbeats 1200000 in
private theorem direct14 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (sa : A.card=3) (sb : B.card=5) (sc : C.card=3)
    (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q')
    (hit : ∃ x∈A,∃ y∈B,Blocked M e (P+Q'+14*(l+1)) x y) :
    PairIn M 2 (P+Q'+14*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let T:=R+14*(l+1)
  have rt : R≤T:=by omega
  have tt : R+(A.card*B.card-1)*(l+1)≤T := by rw [sa,sb]
  have ct : R+(C.card-1)*(l+1)≤T:=by rw [sc];unfold T;omega
  have cop : Nat.Coprime A.card B.card := by rw [sa,sb];decide
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
      obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
      have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from tt) wl ed
      rw [wx,wy] at p
      exact p
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint A B C cb.1 cover all ca' ca.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint B A C ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (all i hi j hj).rev) cb' cb.1
      exact fail (SplitWindow.relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h

theorem withThree14 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+14*(l+1) := by
  refine compactEleven M hs a size reach e c ei onto entry v depth bad earlier _ ?_ (by omega)
  intro _ multi P R p3 p5 _
  have perm (u : List α) (h : u.length≤l) := earlier u (by omega)
  obtain ⟨A,B,C,ca,cb,cc,cover,fit⟩:=threeCells14 M reach e c ei onto l (v.length-1)
    (by omega) small (fun u h => earlier u (by omega)) multi
  rcases fit with ⟨cop,cap⟩|⟨sa,sb,sc⟩
  · exact triPrice14 M hs reach a e c onto entry l perm A B C ca cb cc cover cop cap P R p3 p5
  by_contra fail
  have paint:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P R p3 p5)
  obtain ⟨x,hx,y,hy,h⟩:=crossCut M hs reach a e c onto entry (P+R) (P+R+14*(l+1))
    (by omega) paint fail B cb.1 cb.2.1
  rcases cover y with t|t|t
  · exact fail (direct14 M hs reach a e c onto entry l perm A B C ca cb cc cover sa sb sc
      P R p3 p5 ⟨y,t,x,hx,h.rev⟩)
  · exact hy t
  · exact fail (direct14 M hs reach a e c onto entry l perm C B A cc cb ca
      (fun i => by have := cover i;tauto) sc sb sa P R p3 p5 ⟨y,t,x,hx,h.rev⟩)

end LongReturns.Window55

namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1500000 in
theorem strongBelow90 (graph : Palette55.Boundary) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Window54.cap 89 (Fintype.card Q) := by
  by_cases top : 90≤Fintype.card Q
  · rw [Window54.cap,if_neg (by omega)]
    exact elevenFrom90 M hs a rank.le top
  have floor : (if Fintype.card Q<89 then 7743 else 7744+176*(Fintype.card Q-89))≤Window54.cap 89 (Fintype.card Q) := by
    split
    · rename_i h
      rw [Window54.cap,if_pos h];decide
    · exact line 89 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=Palette55.elevenTwo M hs graph ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤Window54.cap 89 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 80≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=orbitMiddle M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-3*(v.length-1)+1
  obtain ⟨z,hz,zl⟩:=withThree14 M hs a bot reach e c ei onto entry v (by omega) bad earlier
    l (by split at floor <;> omega) (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom89 (graph : Palette55.Boundary) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 89≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 89 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongBelow90 graph D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window55

namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def ShortOddCover : Prop :=
  ∀ g r : ℕ,3≤g → g%2=1 → r+3≤2*g → Cover g r
theorem boundaryOfCover (graph : ShortOddCover) : Boundary :=
  ⟨graph 7 11 (by decide) (by decide) (by decide),graph 9 11 (by decide) (by decide) (by decide)⟩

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

namespace LongReturns.Projected55
open Finset OddCycle Palette55 ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem shortOdd : ShortOddCover := by
  intro g r ge odd size I dec R sym U uc small
  exact OddProjection.rainbow sym ge odd U (by omega) small

theorem boundary : Palette55.Boundary := boundaryOfCover shortOdd
theorem elevenFrom89 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 89≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  exact Window55.elevenFrom89 boundary M hs a rank ge

end LongReturns.Projected55


theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro α Q inst dec M hs a
  dsimp only
  intro r n
  exact LongReturns.Projected55.elevenFrom89 M hs a r n
