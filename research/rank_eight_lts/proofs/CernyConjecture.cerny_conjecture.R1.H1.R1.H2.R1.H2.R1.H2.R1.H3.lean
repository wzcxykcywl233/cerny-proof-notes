import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A low-rank letter in a synchronizing automaton

We give uniform bounds in original letters, including transient states.
A shortest singular return gives two words for early collisions. For
later collisions, control the cost of reaching one or two orbits at
different radii. Odd-cycle colouring avoids paying twice at even ranks.
Small state counts use separate estimates. A terminal component retaining full rank is entered in one
letter, and a smaller image uses the lower-rank estimate.

Based on sections 51–54 of cerny-proof-notes by @wzcxykcywl233. The
short ball and shortest exit arguments adapt the previous rank-five
work, including @neiam00's short exit. The original parent supplies the
short fiber collision. Matching and two-word arguments are included
here so that no sibling proof is needed as an import.
-/
namespace LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-- A forward ball around a nonempty finite set gains a state at every
radius until it fills a strongly connected DFA. -/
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


/-- Any reachable exit from a finite set is reachable in at most its cardinality
steps, since a shortest exit path visits each interior state at most once. -/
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

theorem regularNeighbors {α J : Type*} [Fintype J] [DecidableEq J] (D : DFA α J)
    (injective : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List α,D.evalFrom i w=j) (nb : J → Finset J)
    (stable : ∀ i a,(nb i).image (fun j => D.step j a)⊆nb (D.step i a)) :
    ∀ i j,(nb i).card=(nb j).card := by
  have mono (i : J) (w : List α) : (nb i).card≤(nb (D.evalFrom i w)).card := by
    induction w generalizing i with
    | nil => exact le_rfl
    | cons a w ih =>
      have m := card_le_card (stable i a)
      rw [card_image_of_injective _ (injective a)] at m
      exact m.trans (ih _)
  intro i j
  obtain ⟨w,eq⟩ := reach i j
  obtain ⟨z,eq'⟩ := reach j i
  exact le_antisymm (eq ▸ mono i w) (eq' ▸ mono j z)

theorem merge {α J : Type*} [Fintype J] [DecidableEq J] (D : DFA α J) (s : J → J)
    (injective : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List α,D.evalFrom i w=j)
    (rank : (univ.image s).card+1=Fintype.card J) (x y : J) (ne : x≠y) (hit : s x=s y)
    (connected : ∀ U : Finset J,U.Nonempty → U≠univ →
      ∃ i∈U,∃ j∉U,∃ w : List α,({D.evalFrom i w,D.evalFrom j w}:Finset J)={x,y}) :
    ∀ i j : J,∃ w : List (Option α),(withGate D s).evalFrom i w=(withGate D s).evalFrom j w := by
  classical
  let M := withGate D s
  let bad (i j : J) := ¬∃ w : List (Option α),M.evalFrom i w=M.evalFrom j w
  let nb (i : J) := univ.filter (bad i)
  have mem (i j : J) : j∈nb i ↔ bad i j := by simp [nb]
  have irrefl (i : J) : ¬bad i i := fun h => h ⟨[],rfl⟩
  have symmetric (i j : J) (b : bad i j) : bad j i := by rintro ⟨w,e⟩;exact b ⟨w,e.symm⟩
  have persists (a : Option α) (i j : J) (b : bad i j) : bad (M.step i a) (M.step j a) := by
    rintro ⟨w,e⟩
    exact b ⟨a::w,e⟩
  have stable (i : J) (a : α) : (nb i).image (fun j => D.step j a)⊆nb (D.step i a) := by
    intro z hz;obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (mem _ _).mpr (persists (some a) _ _ ((mem _ _).mp hj))
  have regular := regularNeighbors D injective reach nb stable
  have transport (i : J) (a : α) : (nb i).image (fun j => D.step j a)=nb (D.step i a) :=
    eq_of_subset_of_card_le (stable i a) (by rw [card_image_of_injective _ (injective a),regular (D.step i a) i])
  have preTwin (i j : J) (w : List α) (eq : nb (D.evalFrom i w)=nb (D.evalFrom j w)) : nb i=nb j := by
    induction w generalizing i j with
    | nil => exact eq
    | cons a w ih =>
      have e := ih (D.step i a) (D.step j a) eq
      rw [←transport,←transport] at e
      exact (Finset.image_injective (injective a)) e
  let R := univ.erase x
  have same : R.image s=univ.image s := by
    apply le_antisymm (image_subset_iff.mpr (fun i _ => mem_image_of_mem s (mem_univ i)))
    intro z hz;obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    by_cases eq : u=x
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq ▸ hit.symm⟩
    · exact mem_image.mpr ⟨u,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩
  have rc : R.card+1=Fintype.card J := by simpa [R] using card_erase_add_one (mem_univ x)
  have one := injOn_of_card_image_eq (show (R.image s).card=R.card by rw [same];omega)
  have k : ¬bad x y := fun n => n ⟨[none],hit⟩
  have inR (i : J) (hx : i=x ∨ i=y) : nb i⊆R := by
    intro t ht
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro e
    have b := (mem _ _).mp ht
    rcases hx with rfl|rfl
    · exact irrefl _ (e ▸ b)
    · exact k (symmetric _ _ (e ▸ b))
  have gateImage (i : J) (hx : i=x ∨ i=y) : (nb i).image s=nb (s i) := by
    have subset : (nb i).image s⊆nb (s i) := by
      intro z hz;obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem _ _).mpr (persists none _ _ ((mem _ _).mp ht))
    apply eq_of_subset_of_card_le subset
    rw [card_image_of_injOn (fun _ h _ h' e => one (inR i hx h) (inR i hx h') e),regular (s i) i]
  have twins : nb x=nb y := by
    have eq : (nb x).image s=(nb y).image s := by rw [gateImage x (.inl rfl),gateImage y (.inr rfl),hit]
    ext t
    constructor
    · intro h
      obtain ⟨q,hq,hv⟩ := mem_image.mp (eq ▸ mem_image_of_mem s h)
      exact one (inR y (.inr rfl) hq) (inR x (.inl rfl) h) hv ▸ hq
    · intro h
      obtain ⟨q,hq,hv⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem s h)
      exact one (inR x (.inl rfl) hq) (inR y (.inr rfl) h) hv ▸ hq
  have kernelEdge (i j : J) (w : List α) (edge : ({D.evalFrom i w,D.evalFrom j w}:Finset J)={x,y}) : nb i=nb j := by
    apply preTwin i j w
    have p : D.evalFrom i w∈({x,y}:Finset J) := edge ▸ (show D.evalFrom i w∈({D.evalFrom i w,D.evalFrom j w}:Finset J) by simp)
    have q : D.evalFrom j w∈({x,y}:Finset J) := edge ▸ (show D.evalFrom j w∈({D.evalFrom i w,D.evalFrom j w}:Finset J) by simp)
    simp only [mem_insert,mem_singleton] at p q
    rcases p with a|a <;> rcases q with b|b <;> rw [a,b] <;> simp_all
  intro i j
  let U := univ.filter (fun z => nb z=nb i)
  have ui : i∈U := by simp [U]
  have all : U=univ := by
    by_contra proper
    obtain ⟨a,ha,b,hb,w,e⟩ := connected U ⟨i,ui⟩ proper
    exact hb (mem_filter.mpr ⟨mem_univ _,(kernelEdge a b w e).symm.trans (mem_filter.mp ha).2⟩)
  have univj : j∈U := all ▸ mem_univ _
  have eq := (mem_filter.mp univj).2
  by_contra no
  have h : j∈nb i := (mem _ _).mpr no
  exact irrefl j ((mem _ _).mp (eq ▸ h))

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

/- Saturation of the physical return-depth bound forces the full fibre
kernel, a common hyperplane, and one genuine final-layer transversal. -/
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

theorem full [Fintype Q] (M : DFA α Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (d : ℕ)
    (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List α,¬Function.Injective (ret M e c w)) :
    level M e d=(push c).ker ∧ ∀ i≤d,finrank ℚ (level M e i)=i := by
  obtain ⟨within,next⟩:=strict M e c d short late
  have top:=Submodule.finrank_mono within
  rw [ker_size c onto,←dim] at top
  have chain (i j : ℕ) (ij : i≤j) (jd : j≤d) :
      finrank ℚ (level M e i)+(j-i)≤finrank ℚ (level M e j) := by
    induction j with
    | zero =>
      have : i=0 := by omega
      subst i;simp
    | succ j ih =>
      by_cases eq : i=j+1
      · rw [eq];simp
      have old:=ih (by omega) (by omega)
      have step:=Submodule.finrank_lt_finrank_of_lt (next j (by omega))
      omega
  have exactDim (i : ℕ) (id : i≤d) : finrank ℚ (level M e i)=i := by
    have l:=chain 0 i (by omega) id;have r:=chain i d id le_rfl;omega
  refine ⟨Submodule.eq_of_le_of_finrank_eq within ?_,exactDim⟩
  rw [exactDim d le_rfl,ker_size c onto,dim]

noncomputable def test (M : DFA α Q) (c : Q → I) (a : α) := push (fun q => c (M.step q a))

theorem previous (M : DFA α Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w)) (a : α) :
    level M e (d-1)≤(test M c a).ker := by
  apply Submodule.span_le.mpr;rintro _ ⟨w,wl,rfl⟩
  change push (fun q => c (M.step q a)) (diff M e w)=0
  rw [projected]
  have fw:=bij (short (w++[a]) (by simp;omega))
  have fa:=bij (short [a] (by simp;omega))
  have h : ret M e (fun q => c (M.step q a)) w=ret M e c (w++[a]) := by
    funext i;simp [ret,row,DFA.evalFrom_of_append]
  rw [h,fw]
  exact sub_eq_zero.mpr fa.symm

theorem common [Fintype Q] (M : DFA α Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List α,¬Function.Injective (ret M e c w)) :
    ∃ u : List α,u.length=d ∧ diff M e u∉level M e (d-1) ∧
      ∀ a : α,¬(push c).ker≤(test M c a).ker →
        (push c).ker ⊓ (test M c a).ker=level M e (d-1) ∧ test M c a (diff M e u)≠0 := by
  obtain ⟨all,counts⟩:=full M e c onto d dim short late
  let K:=(push c).ker
  let H:=level M e (d-1)
  have hk : H≤K := (mono M e (Nat.sub_le _ _)).trans all.le
  have hkdim := counts (d-1) (Nat.sub_le _ _)
  have kdim:=ker_size c onto
  have smaller : ¬K≤H := by
    intro incl
    have ok:=Submodule.finrank_mono incl
    change finrank ℚ (push c).ker≤finrank ℚ (level M e (d-1)) at ok;omega
  have witness : ∃ u : List α,u.length≤d ∧ diff M e u∉H := by
    by_contra! none;apply smaller
    rw [show K=level M e d from all.symm];apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩;exact none w wl
  obtain ⟨u,ul,nold⟩:=witness
  have exactLen : u.length=d := by by_contra bad;exact nold (gen M e u (by omega))
  refine ⟨u,exactLen,nold,?_⟩
  intro a nz
  let B:=K ⊓ (test M c a).ker
  have sub : H≤B := le_inf hk (previous M e c d dp short a)
  have prop : B<K := lt_of_le_not_ge inf_le_left (fun h => nz (h.trans inf_le_right))
  have bl:=Submodule.finrank_lt_finrank_of_lt prop
  have eq : B=H := (Submodule.eq_of_le_of_finrank_le sub (by
    change finrank ℚ B≤finrank ℚ (level M e (d-1));change finrank ℚ B<finrank ℚ (push c).ker at bl;omega)).symm
  refine ⟨eq,?_⟩;intro zero
  apply nold;rw [←eq]
  exact ⟨all.le (gen M e u ul),zero⟩

end SaturatedLayers

/- A short-return partition into three nonempty colours costs at least
two independent physical observations at every distance up to its radius.
This uses only the true shortest exits from the three colour pools. -/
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

/-- For each colour, one physical difference is invisible at radius k and
moves mass away from that colour in exactly k+1 raw letters. -/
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

theorem bound [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (ontoC : Function.Surjective c) (onto : Function.Surjective g)
    (l D : ℕ) (ld : l≤D)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w))
    (stable : ∀w : List A,w.length≤l → ∀i,g (ret M e c w i)=g i) :
    D+l≤Fintype.card Q-Fintype.card I := by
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
  obtain ⟨_,inc⟩:=SaturatedLayers.strict M e c D perms late
  have dims (i : ℕ) (id : i≤D) : i≤finrank ℚ (level M e i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have prior:=ih (by omega)
      have advance:=Submodule.finrank_lt_finrank_of_lt (inc i (by omega))
      omega
  have lower : level M e (D-l) ≤ blind M c g l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    refine ⟨(invisible M e c w base).mpr (perms w (by omega)),?_⟩
    intro u ul
    have proj : scan M c g u (diff M e w)=
        push g (tally (ret M e c (w++u))-tally (ret M e c u)) := by
      unfold scan
      rw [projected,map_sub,push_tally,push_tally]
      simp [ret,row,Function.comp_def,DFA.evalFrom_of_append] <;> rfl
    rw [proj,bij (perms _ (by simp;omega)),bij (perms _ (by omega)),sub_self,map_zero]
  have a1:=Submodule.finrank_mono lower
  have a2:=dims (D-l) (by omega)
  omega

end LateWindow

end LongReturns

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open LongReturns
/- Terminal capture and suffix replay for a finite synchronizing DFA.
The hypotheses only require a nonempty closed subset, and the captured
survivors and the final suffix all use the same physical word. -/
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

/-- Only survivors outside D have to be moved. -/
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

/-- A prefix of rank ≤ k and any reset suffix for D yield a reset word.
The case k=5 is the rank-five terminal splice. -/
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

/-- The states reachable from a reset target give a nonempty closed,
strongly connected restriction, and its alphabet is the original alphabet. -/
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
/- A coarse finite-subset bound for small terminal components. -/
namespace CernyTerminalBudgets
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-- A coarse bound for terminal restrictions of fewer than five states. -/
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

/- Additional physical distance layers constrain a window of permutations. -/
namespace LongReturns
/- Mixed bound for early physical arrivals and late return collisions.
A split of a distance layer costs one extra dimension, independently of
all other layers and of the three-block projection. -/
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

theorem plain [Fintype Q] [Fintype I] (ontoC : Function.Surjective c) (D : ℕ)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w)) :
    D+losses M e D≤Fintype.card Q-Fintype.card I := by
  obtain ⟨top,dims⟩:=growth M e c D perms late
  rw [←ker_size c ontoC]
  exact (dims D le_rfl).trans (Submodule.finrank_mono top)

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

theorem rigid [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (ontoC : Function.Surjective c) (onto : Function.Surjective g)
    (l D : ℕ) (ld : l≤D)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w))
    (stable : ∀w : List A,w.length≤l → ∀i,g (ret M e c w i)=g i)
    (sat : Fintype.card Q-Fintype.card I≤D+l) :
    ∀ j,j<D-l → Uniform M e j := by
  classical
  have b:=bound M e c g reach ontoC onto l D ld perms late stable
  intro j jl
  by_contra bad
  have pos : 0<losses M e (D-l):=card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr jl,bad⟩⟩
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


/- Colour the hard pairs on any four labels after every triple has an easy pair. -/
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

theorem paint (b : Fin 6→Bool) (h : noTri b) : ∃ p : Fin 4→Fin 2,covers b p := by
  revert b
  unfold noTri covers
  decide +kernel
end FourPalette


/- Two colors suffice on four physical labels once every triple has a cheap pair. -/
namespace FourPhysical
open ChromaticFive Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*}

private theorem everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
    Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
  classical
  by_contra! bad
  obtain ⟨xy,xz,yz⟩ := bad
  have xy' : ¬ Cheap M B y x := fun a => xy a.symm
  have xz' : ¬ Cheap M B z x := fun a => xz a.symm
  have yz' : ¬ Cheap M B z y := fun a => yz a.symm
  have nxy : x≠y := fun e => xy (e ▸ Cheap.refl _ _ _)
  have nxz : x≠z := fun e => xz (e ▸ Cheap.refl _ _ _)
  have nyz : y≠z := fun e => yz (e ▸ Cheap.refl _ _ _)
  have nyx := nxy.symm
  have nzx := nxz.symm
  have nzy := nyz.symm
  let s : Fin 3→Q := ![x,y,z]
  have si : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [s]
  obtain ⟨i,j,diff,ed⟩ := h s si
  fin_cases i <;> fin_cases j <;> simp_all [s]

theorem color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
    ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
  classical
  let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
  let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
  have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
    ⟨Cheap.symm,Cheap.symm⟩
  have eqv (i j : Fin 4) : FourPalette.edge b i j=true ↔ Cheap M B (e i) (e j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (Cheap.refl _ _ _)
            | simpa [FourPalette.edge,b,bit] using sym _ _

  have ok : FourPalette.noTri b := by
    intro i j k
    simpa only [eqv] using everyThree M h (e i) (e j) (e k)
  obtain ⟨p,hp⟩ := FourPalette.paint b ok
  exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩
end FourPhysical


/- A linear physical cost after reaching four labels from a five-point entry. -/
namespace ChromaticFourTail
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
private theorem labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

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

private theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩

theorem finish (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 4≤Fintype.card Q)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4)
    (B C : ℕ) (four : PairIn M 4 B) (three : PairIn M 3 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+B+2*C+Fintype.card Q-1 := by
  classical
  obtain ⟨f,_,g,ent4⟩ := label M z 4 hn r4
  obtain ⟨q,cq⟩ := FourPhysical.color M three f
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) f z g ent4 q _ cq
  obtain ⟨u,ul,hu⟩ := drop M 4 _ four _ r4
  obtain ⟨x,xl,hx⟩ := drop M 3 _ three _ hu
  obtain ⟨y,yl,hy⟩ := drop M 2 _ two _ hx
  refine ⟨z++u++x++y,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hy),?_⟩
  simp only [List.length_append]
  omega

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

/- A matching or a strictly larger common core gives a uniform improvement,
including the case where the next rank is exactly half the available labels. -/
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

/-- A word of rank at most k gives an initial price on every k-set. -/
theorem start (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    PairIn M k (b.length + (Fintype.card Q - (k - 1))) := by
  obtain ⟨e, _, c, entry⟩ := label M b k hi rank
  have p := ChromaticFourTail.step M hs lo e b c entry id 0
    (fun i j h => by change i = j at h; subst j; exact Cheap.refl _ _ _)
  exact relax p (by omega)

/-- The word used to pay this step may be any earlier word with a
sufficiently small image. Its actual rank may be below the cap. -/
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

/-- Extend the actual prefix. If a step has already been skipped by a
larger rank drop, the empty suffix is allowed. -/
private theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 19*b.length + 18*Fintype.card Q - 67 := by
  have p6 := start M hs b 6 (by decide) ge rank
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 b rank
  have p5 := reuse M hs b 5 6 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 6 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs b 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 30*b.length + 29*Fintype.card Q - 130 := by
  have p7 := start M hs b 7 (by decide) ge rank
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 b rank
  have p6 := reuse M hs b 6 7 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 7 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 8) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 45*b.length + 44*Fintype.card Q - 227 := by
  have p8 := start M hs b 8 (by decide) ge rank
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 b rank
  have p7 := reuse M hs b 7 8 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 9) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 67*b.length + 66*Fintype.card Q - 391 := by
  have p9 := start M hs b 9 (by decide) ge rank
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 b rank
  have p8 := reuse M hs b 8 9 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 9 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10 ≤ Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 10) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 96*b.length + 95*Fintype.card Q - 629 := by
  have p10 := start M hs b 10 (by decide) ge rank
  obtain ⟨u9, l9, r9⟩ := advance M 10 _ p10 b rank
  have p9 := reuse M hs b 9 10 8 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 u9 r9
  have p8 := reuse M hs b 8 10 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

end LongReturns.LowWord.Reuse

namespace LongReturns.SevenFrontier
open Finset ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem extendImage (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem sevenSix (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7 ≤ Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card ≤ 6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 11*u6.length + 8*b.length + 18*Fintype.card Q - 64 := by
  have p6 := start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5, l5, r5⟩ := extendImage M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 7 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := extendImage M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

end LongReturns.SevenFrontier


/- Short physical returns as a weighted DFA on arbitrary finite labels. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q I : Type*}

abbrev Letter (α : Type*) (k : ℕ) := {u : List α // u.length ≤ k}

def action (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : DFA (Letter α k) I where
  start := c M.start
  step i u := c (M.evalFrom (e i) u.val)
  accept := Set.univ

/-- An injective short return maps a closed finite set onto itself. -/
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

/-- A proper orbit and its complement would each need k extra physical states. -/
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

/-- Two nested proper closed sets would give three nonempty invariant colors. -/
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

theorem growth (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (l k D : ℕ) (lk : l≤k) (kd : k≤D)
    (size : Fintype.card Q < Fintype.card I+2*k)
    (money : Fintype.card Q-Fintype.card I < D+l)
    (perm : ∀ u : List α,u.length≤D → Function.Injective (ret M e c u))
    (late : ∃ u : List α,¬ Function.Injective (ret M e c u)) (m : ℕ) :
    Growth (action M e c k) (fun u => u.val.length+1) (k+1+m*(l+1)) (m+1) := by
  classical
  exact WeightedBallGrowth.grow (action M e c k) _ (fun u => u.val.length≤l) (l+1) (k+1)
    (Nat.add_le_add_right lk 1) (fun _ h => Nat.add_le_add_right h 1)
    (fun u => Nat.add_le_add_right u.property 1)
    (full M reach e c k size (fun _ h => perm _ (h.trans kd)))
    (noChain M reach e c l k D lk kd money perm late) m

end LongReturns.OrbitWindow

/- Two independent ways to rule out a third orbit. -/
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

/- Choose the first singular return and the two orbit scales. -/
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

omit [DecidableEq Q] in
theorem window (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (e : Fin r→Q) (c : Q→Fin r) (v : List α)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (k : ℕ) (kd : k<v.length) (lk : (Fintype.card Q-r)/3+1≤k) :
    radius (Fintype.card Q) r v.length≤k ∧ Two M e c (radius (Fintype.card Q) r v.length) k := by
  unfold radius
  refine ⟨by omega,?_⟩
  by_cases h : (Fintype.card Q-r)/3+1≤Fintype.card Q-r+2-v.length
  · rw [min_eq_left h]
    exact thirds M reach e c _ k lk (by simp;omega) (fun u hu => earlier _ (by omega))
  · rw [min_eq_right (by omega)]
    exact noChain M reach e c _ k (v.length-1) (by omega) (by omega) (by simp;omega)
      (fun u hu => earlier _ (by omega)) ⟨v,bad⟩
end LongReturns.OrbitWindow

/- Lift local moves to the original alphabet, keeping the actual
configuration from one compression to the next. -/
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

/-- Every j-element subset can cover a collapsed pair using the given cost.
The whole word returns to the labelled image. -/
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


/- The section 52 matching proof only needs the local edge bound on the image. -/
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

/- Positive weighted avoidance of two forbidden labels. The alphabet is
arbitrary, each letter acts injectively, and five or more labels suffice. -/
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
/-- A pairwise-intersecting set of edges with no common vertex is supported on
a triangle. The proof uses the three possible edges of that triangle. -/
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

/- Sharper two-price bounds for arbitrary permutation automata on at
least five labels. No enumeration of permutations or alphabets is used. -/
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


theorem alternative (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (nI : 5≤Fintype.card I) (p : γ→ℕ) (cheap : γ→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List γ, D.evalFrom i w=j)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    (∃ w : List γ,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F) ∨
      (H=F ∧ Stable D cheap F) := by
  classical
  by_cases hit : ∃ w : List γ,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F
  · exact Or.inl hit
  push Not at hit
  exact Or.inr (forced D perm nI p cheap L₀ K lk cp fp reach chain H F holes forbid _ le_rfl hit).2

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

/- A real prefix and two local collision prices, from one singular
return. All lengths refer to original letters. -/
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

/-- Use the same local price twice, for the actual last turn and for
a bound on any set one rank lower, without redoing the projection. -/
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

/- At a nearly maximal nontransitive radius, the two deep closed pools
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

end LongReturns.SplitWindow

/- A six-point word from the first turn pays for the last triple.
The actual prefix continues through the second turn. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem eightCost (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 8≤Fintype.card Q)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤15*v.length+4*((k+1)+(l+1))+7*toll (k+1) (l+1)+11*Fintype.card Q+6 := by
  obtain ⟨⟨z,zl,z5⟩,p5⟩ := bounds M hs a 8 (by decide) e c entry onto l k lk perm all chain v bad
  have low : (univ.image (ret M e c v)).card≤7 := by
    have up := (univ.image (ret M e c v)).card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 8)).card := by
      simp only [card_univ,Fintype.card_fin] at up ⊢
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  obtain ⟨one,_⟩ := turns M a e c entry (by decide) l k lk perm all chain v bad
  obtain ⟨u,X,ul,xc,lands⟩ := continueAt M e 7 _ (by decide) one (a::(v++[a])) _ low
    (fun q => ⟨_,mem_image_of_mem _ (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  have six : (univ.image (fun q => M.evalFrom q u)).card≤6 := by
    have sub : univ.image (fun q => M.evalFrom q u) ⊆ X.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := lands q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans xc)
  have eight : (univ.image (fun q => M.evalFrom q [a])).card≤8 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p4 := LowWord.Reuse.reuse M hs [a] 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) eight _ p5
  have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) six _ p4
  obtain ⟨y,yl,yr⟩ := drop M 5 _ p5 _ z5
  have z4 : (univ.image (fun q => M.evalFrom q (z++y))).card≤4 := by
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using yr
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ z4 _ _ p4 p3
  simp only [List.length_cons,List.length_append,List.length_nil] at ul wl
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- Select the first transitive menu. Combine the preceding invariant
cut with the initial permutation window to control the cheaper menu. -/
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

/-- The linear price is also useful on a smaller terminal component. -/
theorem eightLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-7) (late : (Fintype.card Q-8)/2+1<v.length)
    (lower : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+437≤176*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  obtain ⟨w,hw,wl⟩ := eightCost M hs a e c entry onto lower l k lk
    (fun _ h => perm _ (h.trans_lt small)) tr two v bad
  simp only [Fintype.card_fin] at phys window
  unfold toll at wl
  exact ⟨w,hw,by omega⟩

theorem eightLate (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-7) (late : (Fintype.card Q-8)/2+1<v.length)
    (lower : 35≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := eightLinear M hs reach a e c entry v bad perm hi late (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lower
  rw [hj] at wl ⊢
  rw [show 35+j-1=j+34 by omega,show (j+34)^2=j*j+68*j+1156 by ring]
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- Reuse of the same three initial return lengths at ranks nine and ten. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDrop (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

theorem threeStops (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (lo : 6≤r)
    (a : α) (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-r+1) (late : (Fintype.card Q-r)/2+1<v.length) :
    ∃ (K L : ℕ) (x y z : List α),
      2*K+L≤Fintype.card Q-r+6 ∧ v.length+L≤Fintype.card Q-r+3 ∧
      (univ.image (fun q => M.evalFrom q [a])).card≤r ∧
      x.length≤v.length+2 ∧ (univ.image (fun q => M.evalFrom q x)).card≤r-1 ∧
      y.length≤2*v.length+3+K+L ∧ (univ.image (fun q => M.evalFrom q y)).card≤r-2 ∧
      z.length≤3*v.length+4+K+L+toll K L ∧ (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      PairIn M (r-3) (toll K L+(v.length+1)+1+(Fintype.card Q-(r-5))) := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];exact hi) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,zr⟩,p⟩ := bounds M hs a r lo e c entry onto l k lk good tr two v bad
  let X := univ.image (ret M e c v)
  have low : X.card≤r-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin r)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,_⟩ := turns M a e c entry (by simp;omega) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (r-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin r))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  refine ⟨k+1,l+1,x,y,z,by omega,by omega,?_,xl.le,(project _ _ lands).trans low,
    by omega,(project _ _ landsY).trans (by omega),by omega,zr,p⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

theorem nineLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+876≤267*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r9,xl,rx,yl,ry,zl,rz,p6⟩ :=
    threeStops M hs reach 9 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) r9 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs x 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤22*v.length+4*(K+L)+11*toll K L+18*Fintype.card Q-3 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

theorem tenLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1543≤387*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r10,xl,rx,yl,ry,zl,rz,p7⟩ :=
    threeStops M hs reach 10 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDrop M 7 _ p7 z rz
  have p6 := reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p7
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l5 l4 wl
  have price : w.length≤29*v.length+7*(K+L)+15*toll K L+29*Fintype.card Q-28 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- Distinct labels can be separated by any nontrivial cut when the
return action on a prime number of labels is transitive. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G Z : Type*}

/-- Finite-state partition refinement, with the actual word length counted. -/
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

/-- Equivariance on a transitive prime action forces any nonconstant
family of observations to separate all the labels. -/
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

/- Find one cheap edge across the cut by testing its two endpoints
against the reverse return action. -/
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

/- The product action on two orbits of coprime size is transitive. -/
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
/- A single affordable pair controls all pairs through two short orbits. -/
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

/- A prime number of labels forces synchronization by the transitive
permutation letters and a single arbitrary singular gate. -/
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

/-- Every minimum image intersects each fiber of a minimum-rank map once.
Double counting shows that the rank divides the number of labels. -/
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

/- In the unmerged-pair graph, a permutation costs at most K. A singular
gate is needed only at a vertex-transitive graph, whose number of edges
is a multiple of the prime degree. -/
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

theorem pair (M : DFA α Q) (e : Fin 7 → Q) (D : DFA γ (Fin 7))
    (p : γ → ℕ) (K S : ℕ) (ks : K≤S) (cheap : ∀ a,p a≤K)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (raw : ∀ w : List γ,∃ t : List α,t.length≤cost p w ∧ ∀ i,M.evalFrom (e i) t=e (D.evalFrom i w))
    (h : List α) (hl : h.length≤S) (s : Fin 7 → Fin 7) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (singular : ¬Function.Injective s) (x y : Fin 7) : Cheap M (18*K+3*S) (e x) (e y) := by
  obtain ⟨w,wl,we⟩ := pairOdd (I:=Fin 7) (by norm_num) (by decide) M e D p K S ks cheap perm reach raw h hl s gate singular x y
  rw [Fintype.card_fin,show Nat.choose 7 2=21 by decide,show 21/7=3 by decide] at wl
  exact ⟨w,by omega,we⟩

end LongReturns.PrimeGate

/- A uniform last-pair price on seven labels, allowing two cheap orbits. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth ChromaticFive
variable {α Q : Type} [Fintype Q]

def lastFee (n S K L : ℕ) := max (18*L+3*S+1) (n-1+S+5*K+11*L)

theorem tail (M : DFA α Q) (a : α) (e : Fin 7→Q) (c : Q→Fin 7)
    (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v))
    (kd : k<v.length) (ge : 7≤Fintype.card Q) :
    PairIn M 2 (lastFee (Fintype.card Q) (v.length+1) (k+1) (l+1)) := by
  classical
  intro f _
  refine ⟨0,1,by decide,?_⟩
  let s:=ret M e c v
  have gate (i : Fin 7) : M.evalFrom (e i) (v++[a])=e (s i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  by_cases short : Trans M e c l
  · obtain ⟨w,wl,eq⟩:=PrimeGate.pair M e (action M e c l) fee (l+1) (v.length+1) (by omega)
      (fun g => Nat.add_le_add_right g.property 1) (fun g => perm g.val (g.property.trans lk))
      short (realize M a e c entry l) _ (by simp) s gate bad (c (f 0)) (c (f 1))
    refine ⟨a::w,by unfold lastFee; simp only [List.length_cons];omega,?_⟩
    change M.evalFrom (M.step (f 0) a) w=M.evalFrom (M.step (f 1) a) w
    rwa [entry,entry]
  · obtain ⟨U,pos,neg,stable⟩ := partition M e c l k short
    have coll : ∃ x y : Fin 7,x≠y ∧ s x=s y := by
      by_contra! avoid
      exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
    obtain ⟨x,y,xy,hit⟩:=coll
    have ed : Cheap M (v.length+1) (e x) (e y) :=
      ⟨v++[a],by simp,by rw [gate,gate,hit]⟩
    obtain ⟨w,wl,h⟩:=twoTail M a e c entry (by decide) k perm all U pos neg l lk stable chain
      _ x y xy ed (f 0) (f 1)
    have ub : U.card*Uᶜ.card-1≤11 := by
      have cc:=U.card_le_univ
      rw [card_compl,Fintype.card_fin]
      rw [Fintype.card_fin] at cc
      interval_cases hU : U.card <;> decide
    have := Nat.mul_le_mul_right (l+1) ub
    simp only [Fintype.card_fin] at wl
    exact ⟨w,by unfold lastFee;omega,h⟩

end LongReturns.OrbitWindow

/- A synchronizing word built from a single singular return. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def price (n d k : ℕ) :=
  let S:=d+1
  let K:=k+1
  let L:=radius n 7 d+1
  6*S+K+L+3*toll K L+3*n+lastFee n S K L

theorem late (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 7≤Fintype.card Q)
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6)
    (k : ℕ) (kd : k<v.length) (lk : (Fintype.card Q-7)/3+1≤k)
    (all : Trans M e c k) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+1≤price (Fintype.card Q) v.length k := by
  obtain ⟨le,chain⟩:=window M reach 7 e c v bad earlier k kd lk
  have perm (u : List α) (h : u.length≤k) := earlier u (lt_of_le_of_lt h kd)
  obtain ⟨⟨z,zl,rz⟩,p4⟩:=bounds M hs a 7 (by decide) e c entry onto _ k le perm all chain v bad
  have p3:=reuse M hs (a::(v++[a])) 3 6 1 (by decide) (by omega) (by decide) (by decide)
    (by decide) r6 _ p4
  have p2:=tail M a e c entry _ k le perm all chain v bad kd ge
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 4 _ p4 _ rz
  obtain ⟨t,tl,rt⟩:=ChromaticFive.drop M 3 _ p3 _ ru
  obtain ⟨w,wl,rw⟩:=ChromaticFive.drop M 2 _ p2 _ rt
  exact ⟨z++u++t++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rw),by
    simp only [List.length_append,List.length_cons,List.length_nil] at tl ⊢
    simp only [price]
    omega⟩

/-- The equality case in the 27-state frontier, without assuming a counterexample. -/
theorem extreme (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (n : Fintype.card Q=27)
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) (d : v.length=21)
    (perm : ∀ u : List α,u.length≤20 → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6) :
    Two M e c 1 11 ∧ (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤446) := by
  have all:=full M reach e c 11 (by simp;omega) (fun u h => perm u (by omega))
  refine ⟨noChain M reach e c 1 11 20 (by decide) (by decide) (by simp;omega) perm ⟨v,bad⟩,?_⟩
  obtain ⟨w,hw,wl⟩:=late M hs reach a e c entry onto (by omega) v bad
    (fun u h => perm u (by omega)) r6 11 (by omega) (by omega) all
  rw [n,d,show price 27 21 11=447 by decide] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- A terminal component retaining rank seven can be entered in one
letter. A smaller rank leaves room for the general terminal splice. -/
namespace LongReturns.SevenSplice
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem assemble {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun x => M.step x a)).card≤7)
    (q : ℕ) (qlo : 20≤q) (qhi : q≤28) (lower : q≤Fintype.card Q)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=7 →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → q≤Fintype.card I → Fintype.card I≤27 →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤(Fintype.card I-1)^2)
    (core : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=7 →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → Fintype.card I<q → (q-1)^2≤29*Fintype.card I-100 →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length+1≤(q-1)^2) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases high : 28≤Fintype.card Q
  · obtain ⟨w, hw, b⟩ := LowWord.Reuse.seven M hs (by omega) [a] rank
    simp only [List.length_singleton] at b
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le high
    rw [hj] at b ⊢
    rw [show 28+j-1=j+27 by omega, show (j+27)^2=j*j+54*j+729 by ring]
    exact ⟨w, hw, by omega⟩
  have budget : 18*Fintype.card Q+1≤(Fintype.card Q-1)^2 := by
    have lo : 20≤Fintype.card Q := qlo.trans lower
    have hi : Fintype.card Q≤27 := by omega
    interval_cases h : Fintype.card Q <;> decide
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases seven : (univ.image (fun x => M.step x a)).card=7
    · exact hard M hs seven connected lower (by omega)
    obtain ⟨w, hw, b⟩ := LowWord.Reuse.six M hs (by omega) [a]
      (by change (univ.image (fun x => M.step x a)).card ≤ 6; omega)
    simp only [List.length_singleton] at b
    exact ⟨w, hw, by omega⟩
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
  have rankD : U.card≤7 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases seven : U.card=7
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [count,seven];exact rank)
    have enter (x : Q) : M.step x a∈D := by
      have mem : M.step x a∈F := mem_image_of_mem _ (mem_univ x)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length+1≤(Fintype.card Q-1)^2 := by
      by_cases large : q≤Fintype.card D
      · obtain ⟨w,hw,b⟩ := hard R syncD seven reachD large (by omega)
        have gap := Nat.pow_lt_pow_left (show Fintype.card D-1<Fintype.card Q-1 by omega)
          (show 2≠0 by decide)
        exact ⟨w,hw,by omega⟩
      have cap := Nat.pow_le_pow_left (show q-1≤Fintype.card Q-1 by omega) 2
      by_cases deep : (q-1)^2≤29*Fintype.card D-100
      · obtain ⟨w,hw,b⟩ := core R syncD seven reachD (by omega) deep
        exact ⟨w,hw,b.trans cap⟩
      have ge : 7≤Fintype.card D := seven ▸ U.card_le_univ
      obtain ⟨w,hw,b⟩ := LowWord.Reuse.seven R syncD ge [a] rankD
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun x => ?_⟩,by simpa using b⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step x a,enter x⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧
      1+7*(Fintype.card Q-D.card)+w.length≤(Fintype.card Q-1)^2 := by
    by_cases ge : 6≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := LowWord.Reuse.six R syncD ge [a] (by change U.card≤6;omega)
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤32 :=
      (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 7 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

end LongReturns.SevenSplice

/- Uniform routing except for two short nontransitive windows. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def cap (n : ℕ) := if n≤21 then n+379 else if n=22 then 439 else 11*((n-7)/2+1)+18*n-34

private theorem regular (n d : ℕ) (lo : 18≤n) (hi : n≤27) (short : (n-7)/2+1<d)
    (upper : d≤n-7+1) : price n d ((n-7)/2+1)≤cap n+1 := by
  simp only [price,lastFee,toll,radius,cap]
  split_ifs <;> omega

private theorem middleFee (n d : ℕ) (lo : 20≤n) (hi : n≤21) (small : 6≤d)
    (upper : d≤8) : price n d 5≤cap n+1 := by
  simp only [price,lastFee,toll,radius,cap,if_pos hi]
  omega

def Exceptional (M : DFA α Q) (a : α) (u l d D k : ℕ) :=
  ∃ (e : Fin 7→Q) (c : Q→Fin 7),Function.Injective e ∧ Function.Surjective c ∧
    (∀ q,M.step q a=e (c q)) ∧
    ∃ v : List α,¬Function.Injective (ret M e c v) ∧ d≤v.length ∧ v.length≤D ∧
    (∀ w : List α,w.length<v.length → Function.Injective (ret M e c w)) ∧
    ¬Trans M e c k ∧ u≤Fintype.card Q ∧ Fintype.card Q≤l ∧
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤11*D+18*Fintype.card Q-34)

theorem classify (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (lo : 18≤Fintype.card Q) (hi : Fintype.card Q≤27) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap (Fintype.card Q)) ∨
    Exceptional M a 22 22 8 8 7 ∨ Exceptional M a 20 21 6 8 5 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,r6⟩:=first M hs a 7 (by decide) rank
  let k:=(Fintype.card Q-7)/2+1
  have run:=late M hs reach a e c entry onto (by omega) v bad earlier r6
  by_cases kd : k<v.length
  · have tr:=full M reach e c k (by simp [k];omega) (fun u h => earlier u (h.trans_lt kd))
    obtain ⟨w,hw,wl⟩:=run k kd (by unfold k;omega) tr
    have g:=wl.trans (regular _ _ lo hi kd vd)
    exact Or.inl ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=SevenFrontier.sevenSix M hs (by omega) [a] _ rank.le r6
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  by_cases easy : w.length≤cap (Fintype.card Q)
  · exact Or.inl ⟨w,hw,easy⟩
  unfold k at kd
  unfold cap at easy
  by_cases n22 : Fintype.card Q=22
  · have d : v.length=8 := by simp [n22] at easy;omega
    by_cases all : Trans M e c 7
    · obtain ⟨x,hx,xl⟩:=run 7 (by omega) (by omega) all
      rw [n22,d] at xl
      have low:=xl.trans (show price 22 8 7≤cap 22 by decide)
      exact Or.inl ⟨x,hx,by rw [n22]; omega⟩
    exact Or.inr (Or.inl ⟨e,c,ei,onto,entry,v,bad,d.ge,d.le,earlier,all,n22.ge,n22.le,w,hw,by omega⟩)
  have size : 20≤Fintype.card Q ∧ Fintype.card Q≤21 ∧ 6≤v.length ∧ v.length≤8 := by
    split_ifs at easy <;> omega
  obtain ⟨ll,hh,dd,uu⟩:=size
  by_cases all : Trans M e c 5
  · obtain ⟨x,hx,xl⟩:=run 5 (by omega) (by omega) all
    have := xl.trans (middleFee _ _ ll hh dd uu)
    exact Or.inl ⟨x,hx,by omega⟩
  exact Or.inr (Or.inr ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,all,ll,hh,w,hw,by omega⟩)

theorem squareCap (n : ℕ) (lo : 21≤n) (hi : n≤27) : cap n≤(n-1)^2 := by
  interval_cases n <;> decide

end LongReturns.OrbitWindow

/- A pair of short orbits acting on a five-set. The six-set collision
and the kernel pair need not use the same suffix. -/
namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
abbrev J := Fin 7
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem sixTurn (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : J→Q) (c : Q→J) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) :
    Turn M e 6 (Fintype.card Q-6+1+1+h.length):=by
  classical
  intro X xc
  let R:=univ.image s
  by_cases easy : ¬Set.InjOn s X
  · unfold Set.InjOn at easy
    push Not at easy
    obtain ⟨x,hx,y,hy,eq,d⟩:=easy
    exact ⟨h,s,by omega,gate,x,hx,y,hy,d,eq⟩
  have inj : Set.InjOn s X:=not_not.mp easy
  have low : 6≤R.card:=by
    have sub : X.image s⊆R:=image_mono s (subset_univ _)
    rw [←xc,←card_image_of_injOn inj]
    exact card_le_card sub
  have high : R.card≤6:=by
    by_contra! ge
    have ub:=R.card_le_univ
    have eq : R.card=(univ : Finset J).card:=by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset J)))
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
theorem rawTwo (M : DFA α Q) (a : α) (e : J→Q) (c : Q→J) (entry : ∀ q,M.step q a=e (c q))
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
theorem land (M : DFA α Q) (e : J→Q) (X : Finset J) (u : List α) (f : J→J)
    (act : ∀ i,M.evalFrom (e i) u=e (f i)) (v : List α) (g : J→J)
    (eff : ∀ i,M.evalFrom (e i) v=e (g i))
    (x y : J) (ne : x≠y) (eq : g x=g y)
    (xx : x∈X.image f) (yy : y∈X.image f) :
    ∃ w : List α,∃ d : J→J,w.length≤u.length+v.length ∧ (∀ i,M.evalFrom (e i) w=e (d i)) ∧
      ∃ i∈X,∃ l∈X,i≠l ∧ d i=d l:=by
  obtain ⟨i,hi,ix⟩:=mem_image.mp xx
  obtain ⟨l,hl,ly⟩:=mem_image.mp yy
  refine ⟨u++v,g ∘ f,by simp,fun z => by rw [DFA.evalFrom_of_append,act,eff];rfl,
    i,hi,l,hl,fun h => ne (by rw [←ix,←ly,h]),?_⟩
  simp [ix,ly,eq]

theorem approach (M : DFA α Q) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e)
    (U T : Finset J) (tc : T.card=5) (m : ℕ) (rich : U.card+m≤(pool c U).card) (un : U.Nonempty) :
    ∃ w : List α,w.length≤Fintype.card Q-(U.card+m+4) ∧ ∃ i∈T,c (M.evalFrom (e i) w)∈U:=by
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
    (Fintype.card Q-(U.card+m+4)) (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
      exact mem_compl.mpr (fun h => none w wl i hi (mem_filter.mp h).2))
  rw [card_image_of_injective _ ei,card_compl] at b
  omega

set_option maxHeartbeats 900000 in
theorem fiveTurn (M : DFA α Q) (a : α) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (j m : ℕ) (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : J) (ne : x≠y) (hit : s x=s y)
    (U : Finset J) (un : U.Nonempty) (uf : U⊆{x,y}) (su : Closed (action M e c j) U)
    (rich : U.card+m≤(pool c U).card)
    (only : ∀ S : Finset J,S.Nonempty → S≠univ → Closed (action M e c j) S → S=U ∨ S=Uᶜ)
    (B : ℕ) (six : Turn M e 6 B)
    (C : ℕ) (c₁ : Fintype.card Q-(m+5)+1+2*(j+1)+h.length≤C)
    (c₂ : Fintype.card Q-(m+6)+1+2*(j+1)+B≤C) :
    Turn M e 5 C:=by
  classical
  intro T tc
  obtain ⟨w,wl,i,hi,inU⟩:=approach M reach e c ei U T tc m rich un
  let V:=T.image (ret M e c w)
  have eff (i : J) : M.evalFrom (e i) (w++[a])=e (ret M e c w i):=by simp [ret,row,DFA.evalFrom_of_append,entry]
  have pos:=card_pos.mpr un
  by_cases inj : Set.InjOn (ret M e c w) T
  swap
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨i,ii,l,li,eq,d⟩:=inj
    exact ⟨w++[a],_,by simp;omega,eff,i,ii,l,li,d,eq⟩
  have vc : V.card=5:=(card_image_of_injOn inj).trans tc
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun r => D.step r b):=perm _ b.property
  have part : ∃ q∈V,q∈U:=⟨_,mem_image_of_mem _ hi,inU⟩
  have setup (t : List (Letter α j)) (tl : t.length≤2) :
      ∃ z : List α,z.length≤w.length+1+2*(j+1) ∧
        ∀ q,M.evalFrom (e q) z=e (D.evalFrom (ret M e c w q) t):=by
    obtain ⟨r,rl,act⟩:=rawTwo M a e c entry j t tl
    exact ⟨(w++[a])++r,by simp;omega,fun q => by rw [DFA.evalFrom_of_append,eff,act]⟩
  have lift (t : List (Letter α j)) (q : J) (mem : q∈V.image (fun r => D.evalFrom r t)) :
      q∈T.image (fun i => D.evalFrom (ret M e c w i) t):=by
    simpa [V,image_image,Function.comp_def] using mem
  rcases coverFive D ip (by decide) _ U (card_pair ne) un uf su only V vc part with left|right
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

end LongReturns.SplitWindow

/- The nontransitive middle window at twenty-two states. -/
namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem afterTurns (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=22) (e : J→Q) (c : Q→J)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) (hl : h.length=9)
    (one : Turn M e 6 15 ∨ Turn M e 5 43) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤435:=by
  classical
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤6:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset J).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset J)))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have r6 : (univ.image (fun q => M.evalFrom q u)).card≤6:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have result : ∃ z : List α,z.length≤80 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤4 ∧ PairIn M 4 64:=by
    rcases one with small|large
    · obtain ⟨z,X,zl,xc,xs⟩:=continueAt M e 6 15 (by decide) small u R low lands
      have r5 : (univ.image (fun q => M.evalFrom q z)).card≤5:=by
        have sub : univ.image (fun q => M.evalFrom q z)⊆X.image e:=by
          intro p hp
          obtain ⟨q,_,rfl⟩:=mem_image.mp hp
          obtain ⟨i,hi,eq⟩:=xs q
          exact mem_image.mpr ⟨_,hi,eq.symm⟩
        exact (card_le_card sub).trans (card_image_le.trans xc)
      have r7 : (univ.image (fun q => M.evalFrom q [a])).card≤7:=by
        have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
          intro p hp
          obtain ⟨q,_,rfl⟩:=mem_image.mp hp
          exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
        exact (card_le_card sub).trans (card_image_le.trans (by simp))
      have p5:=LowWord.localPrice M hs [a] 5 7 (by decide) (by decide) (by decide) e c entry onto 15 small
      have p4:=reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) r7 _ p5
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 5 _ p5 _ r5
      refine ⟨z++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp [u,n] at zl tl ⊢;omega
      · intro f fi
        obtain ⟨i,j,d,r,rl,eq⟩:=p4 f fi
        exact ⟨i,j,d,r,by simp [n] at rl;omega,eq⟩
    · have first:=sixTurn M hs a e c onto entry h s gate bad
      obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad 27 43
        (by simpa [J,n,hl] using first) (by simpa [J] using large)
      have p4:=LowWord.localPrice M hs [a] 4 7 (by decide) (by decide) (by decide) e c entry onto 43 large
      exact ⟨z,by simpa [hl] using zl,by simpa [J] using red,by simpa [n] using p4⟩
  obtain ⟨z,zl,r4,p4⟩:=result
  have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩:=SixPrice.finish M hs (by omega) z r4 _ _ p4 p3
  exact ⟨w,hw,by simp [u,n,hl] at wl;omega⟩

set_option maxHeartbeats 900000 in
theorem nonFull22 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=22) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) (vl : v.length=8)
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (miss : ¬∀ i r : J,∃ w : List (Letter α 7),(action M e c 7).evalFrom i w=r) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤435:=by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : J) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=9:=by simp [h,vl]
  apply afterTurns M hs a n e c onto entry h s gate bad hl
  have coll : ∃ x y : J,x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset J:={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c 2
  have perm (u : List α) (ul : u.length≤7) :=earlier u (by omega)
  have ip (b : Letter α 2) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans (by decide))
  by_cases out : ∀ i : J,∃ w : List (Letter α 2),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset J) (hc : H.card=Fintype.card J-6) :
        ∃ w : List (Letter α 2),cost fee w≤6 ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F:=by
      obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by simpa using hc)
      obtain ⟨w,wl,d⟩:=out i
      have lim (t : List (Letter α 2)) : cost fee t≤t.length*3:=by
        induction t with
        | nil => simp
        | cons b t ih =>
          simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
          have :=b.property
          omega
      exact ⟨w,by have :=lim w;omega,by simpa using d⟩
    have step:=fromAvoid M e D fee ip (realize M a e c entry 2) h s gate x y ne hit 6 6 avoid
    simpa only [hl] using step
  · right
    push Not at out
    obtain ⟨i,stay⟩:=out
    obtain ⟨U,un,uf,su⟩:=trapped D F fc i stay
    have proper : U≠univ:=by
      intro eq;have b:=card_le_card uf;rw [eq,card_univ,Fintype.card_fin] at b;omega
    obtain ⟨_,rich,only⟩:=inherit M reach e c ei onto 2 7 (by decide)
      (by rw [n,Fintype.card_fin];decide) perm miss U un proper su
    have first:=sixTurn M hs a e c onto entry h s gate bad
    exact fiveTurn M a reach e c ei entry 2 7 (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ first 43 (by omega) (by omega)

end LongReturns.SplitWindow

/- A block can have zero weight in the linear escape argument when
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
  obtain ⟨w,out,wl⟩ := LongReturns.short_exit M (g 0) Sᶜ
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

end LongReturns.SplitWindow

/- Rank at most seven, starting at 21 states, without a connectivity hypothesis. -/
namespace RankSevenFromTwentyOne
open Finset LongReturns LongReturns.OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (lo : 18≤Fintype.card Q) (hi : Fintype.card Q≤27) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap (Fintype.card Q) := by
  rcases classify M hs a rank reach lo hi with good | mid | low
  · exact good
  · obtain ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,miss,ll,hh,_⟩:=mid
    obtain ⟨w,hw,wl⟩:=SplitWindow.nonFull22 M hs a (by omega) reach e c ei onto entry v bad
      (by omega) earlier miss
    exact ⟨w,hw,by rw [show Fintype.card Q=22 by omega];exact wl.trans (by decide)⟩
  · obtain ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,miss,ll,hh,_⟩:=low
    obtain ⟨w,hw,wl⟩:=SplitWindow.middle M hs a ll hh reach e c ei onto entry v bad dd uu earlier miss
    exact ⟨w,hw,by simpa only [cap,if_pos hh] using wl⟩

theorem square (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 21≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine SevenSplice.assemble M hs a rank 21 (by decide) (by decide) ge ?_ ?_
  · intro I _ _ D h r reach lo hi
    obtain ⟨w,hw,b⟩:=strong D h a r reach (by omega) hi
    exact ⟨w,hw,b.trans (squareCap _ lo hi)⟩
  · intro I _ _ D h r reach hi deep
    have p : (21-1:ℕ)^2=400 := by decide
    rw [p] at deep ⊢
    obtain ⟨w,hw,b⟩:=strong D h a r reach (by omega) (by omega)
    rw [cap,if_pos (by omega)] at b
    exact ⟨w,hw,by omega⟩

end RankSevenFromTwentyOne

/- A full-rank terminal image takes one step to enter. For smaller
images pay the ordinary entrance cost, then a lower-rank bound. -/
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

/- Two independent low-rank words. In the short first-return regime
the second one improves both the actual prefix and later pair prices. -/
namespace LongReturns.OrbitWindow
open Finset LowWord.Reuse ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem eightEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8 ≤ Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 122 ≤ 15*u7.length + 15*b.length + 29*Fintype.card Q := by
  have p7 := start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩


theorem nineEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9 ≤ Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card ≤ 8) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 215 ≤ 22*u8.length + 23*b.length + 44*Fintype.card Q := by
  have p8 := start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 9 6 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩


theorem tenEarly (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10 ≤ Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card ≤ 9) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + 368 ≤ 29*u9.length + 38*b.length + 66*Fintype.card Q := by
  have p9 := start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8, l8, r8⟩ := advance M 9 _ p9 u9 r9
  have p8 := reuse M hs b 8 10 7 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7, l7, r7⟩ := advance M 8 _ p8 u8 r8
  have p7 := reuse M hs b 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6, l6, r6⟩ := advance M 7 _ p7 u7 r7
  have p6 := reuse M hs b 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5, l5, r5⟩ := advance M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := advance M 5 _ p5 u5 r5
  have p4 := reuse M hs u8 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) r8 _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩


end LongReturns.OrbitWindow

/- Linear estimates on the entire automaton, including transient states. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def sevenBound (n : ℕ) := (47*n-123)/2

private theorem estimate (n d : ℕ) (ge : 7≤n) (early : (n-7)/2+1<d)
    (upper : d≤n-7+1) : price n d ((n-7)/2+1)≤ sevenBound n+1 := by
  simp only [price,lastFee,toll,radius,sevenBound]
  omega

theorem sevenStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤ sevenBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 7 (by decide) rank
  by_cases kd : (Fintype.card Q-7)/2+1<v.length
  · have tr:=full M reach e c ((Fintype.card Q-7)/2+1) (by simp;omega)
      (fun u h => earlier u (h.trans_lt kd))
    obtain ⟨w,hw,wl⟩:=late M hs reach a e c entry onto ge v bad earlier small _ kd (by omega) tr
    have := wl.trans (estimate _ _ ge kd vd)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=SevenFrontier.sevenSix M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold sevenBound;omega⟩

theorem sevenAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤ sevenBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 7 _ rfl rank sevenBound (fun m => 18*m-48) _
    (fun D h rank => sevenStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.six D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold sevenBound; omega
  · intro m lt lo; unfold sevenBound; omega
  · intro m lt lo; unfold sevenBound; omega
  · unfold sevenBound; norm_num; omega

theorem sevenSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 23≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=sevenAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold sevenBound at b
  rw [show 23+j-1=j+22 by omega,show (j+22)^2=j*j+44*j+484 by ring]
  exact ⟨w,hw,by omega⟩


def eightBound (n : ℕ) := max ((73*n-244)/2) ((176*n-437)/5)

theorem eightStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤eightBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 8 (by decide) rank
  by_cases kd : (Fintype.card Q-8)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=eightLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold eightBound;omega⟩
  obtain ⟨w,hw,wl⟩:=eightEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold eightBound;omega⟩

theorem eightAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤eightBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 8 _ rfl rank eightBound (fun m => 29*m-100) _
    (fun D h rank => eightStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.seven D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold eightBound; omega
  · intro m lt lo; unfold eightBound; omega
  · intro m lt lo; unfold eightBound; omega
  · unfold eightBound; norm_num; omega

theorem eightSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 35≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=eightAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold eightBound at b
  rw [show 35+j-1=j+34 by omega,show (j+34)^2=j*j+68*j+1156 by ring]
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- Linear estimates on the entire automaton, including transient states. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def nineBound (n : ℕ) := max ((110*n-450)/2) ((267*n-876)/5)

theorem nineStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=9)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤nineBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 9 (by decide) rank
  by_cases kd : (Fintype.card Q-9)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=nineLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold nineBound;omega⟩
  obtain ⟨w,hw,wl⟩:=nineEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold nineBound;omega⟩

theorem nineAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤nineBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 9 _ rfl rank nineBound (fun m => 44*m-182) _
    (fun D h rank => nineStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.eight D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold nineBound; omega
  · intro m lt lo; unfold nineBound; omega
  · intro m lt lo; unfold nineBound; omega
  · unfold nineBound; norm_num; omega

theorem nineSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 53≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=nineAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold nineBound at b
  rw [show 53+j-1=j+52 by omega,show (j+52)^2=j*j+104*j+2704 by ring]
  exact ⟨w,hw,by omega⟩


def tenBound (n : ℕ) := max ((161*n-776)/2) ((387*n-1543)/5)

theorem tenStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤tenBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 10 (by decide) rank
  by_cases kd : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold tenBound;omega⟩
  obtain ⟨w,hw,wl⟩:=tenEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold tenBound;omega⟩

set_option maxRecDepth 4096 in
theorem tenAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤tenBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 10 _ rfl rank tenBound (fun m => 66*m-324) _
    (fun D h rank => tenStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.nine D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold tenBound; omega
  · intro m lt lo; unfold tenBound; omega
  · intro m lt lo; unfold tenBound; omega
  · unfold tenBound; norm_num; omega

theorem tenSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=tenAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold tenBound at b
  rw [show 78+j-1=j+77 by omega,show (j+77)^2=j*j+154*j+5929 by ring]
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/-
# A first singular return just before the automatic transitivity threshold

This extends the two-pool argument of section 53 from seven labels to
arbitrary rank at least seven. All paths pay for the original letters.
The two closures below concern the rank-nine and rank-ten thresholds.
-/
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

/- A non-bipartite graph contains an injectively labelled odd closed walk.
The only application is to finite sets of labels, with edges representing pairs
that cannot yet be merged at a given price. -/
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

/-- Every graph on a set of at most k+2 vertices is two-colourable if every
induced subgraph of size at most k+1 is, provided k is even. -/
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

/- Pay for only odd-size collisions at the final pair. A projection onto
at most 2m points costs its length, at most n-1 moves to break a colouring,
and one price for each odd size from three to 2m-1. -/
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

theorem turnStep [DecidableEq I] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M e k B) (p : Turn M e (k+1) C) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e e k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],id,by simp,by simpa,fun _ _ => rfl⟩
  obtain ⟨w,f,wl,act,i,hi,j,hj,ne,eq⟩:=p Y (by omega)
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun i _ => act i⟩

theorem localStep [DecidableEq Q] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M id k B)
    (p : ∀ Y : Finset I,Y.card=k+1 → ∃ i∈Y,∃ j∈Y,i≠j ∧ Cheap M C (e i) (e j)) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e id k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],e,by simp,card_image_le.trans small,fun _ _ => rfl⟩
  obtain ⟨i,hi,j,hj,ne,w,wl,eq⟩:=p Y (by omega)
  let f (i : I) := M.evalFrom (e i) w
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun _ _ => rfl⟩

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

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤6)
    (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    PairIn M 2 (B+C+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 6 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (sixPaint M B C t p))

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤8)
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 8 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (eightPaint M B C D t p s))

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (B C D E : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) (r : PairIn M 9 E) :
    PairIn M 2 (B+C+D+E+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 10 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (globalStep M 8 _ E (by decide) (eightPaint M B C D t p s) r))

theorem eightLocal (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C)
    (loc : ∀ X : Finset (Fin 8),X.card=7 → ∃ i∈X,∃ j∈X,i≠j ∧ Cheap M D (e i) (e j)) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _ (localStep M e 6 _ D (by decide) (sixPaint M B C t p) loc)

theorem eightTurns (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : Turn M e 5 C) (s : Turn M e 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _
    (turnStep M e 6 _ D (by decide) (turnStep M e 4 _ C (by decide) (pull M e 4 B (fourPaint M B t)) p) s)

end LongReturns.OddCycle

/- Odd-cycle prices for one low-rank word, or two independent words.
Compared with repeatedly billing a four-point prefix, this saves the
prices of all even-cardinality drops from six onward. -/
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
theorem sixTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b u5 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (r5 : (univ.image (fun q => M.evalFrom q u5)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+32≤6*b.length+6*u5.length+11*Fintype.card Q := by
  have p5:=start M hs u5 5 (by decide) (by omega) r5
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 6 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs b 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) b rank _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤18*b.length+17*Fintype.card Q-62 := by
  have p:=start M hs b 6 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 6 _ p b rank
  obtain ⟨w,hw,wl⟩:=sixTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem sevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+59≤8*b.length+10*u6.length+17*Fintype.card Q := by
  have p6:=start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 7 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 7 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) u6 r6 _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤28*b.length+27*Fintype.card Q-119 := by
  have p:=start M hs b 7 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 7 _ p b rank
  obtain ⟨w,hw,wl⟩:=sevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem eightTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+111≤15*b.length+13*u7.length+27*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) b rank _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤41*b.length+40*Fintype.card Q-202 := by
  have p:=start M hs b 8 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem nineTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+191≤21*b.length+20*u8.length+40*Fintype.card Q := by
  have p8:=start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 9 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 9 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) u8 r8 _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤61*b.length+60*Fintype.card Q-351 := by
  have p:=start M hs b 9 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 9 _ p b rank
  obtain ⟨w,hw,wl⟩:=nineTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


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

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤125*b.length+124*Fintype.card Q-915 := by
  have p:=start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.OddPrices

/- A set in one of two closed orbits cannot be common to all short translates
of a smaller configuration. The price is the number of extra slots plus one. -/
namespace LongReturns.SplitWindow
open Finset

theorem avoidBy {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : X.card<Uᶜ.card)
    (m : ℕ) (diff : X.card<D.card+m) :
    ∃ w : List γ,w.length≤ m ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) := by
  classical
  by_contra! all
  let Y (j : ℕ) := univ.filter (fun i => ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D)
  have mem (j : ℕ) (i : I) : i∈Y j ↔ ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D := by
    simp [Y]
  have inside (j : ℕ) : D⊆Y j := fun i hi => (mem _ _).mpr ⟨[],by simp,hi⟩
  have cover (j : ℕ) (hj : j≤ m) : Y j⊆X := by
    intro i hi
    obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all w (wl.trans hj) hit)
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A perm w
    change A.evalFrom x w=A.evalFrom i w at eq
    rw [hp,hp] at eq
    exact p.injective eq ▸ hx
  have stay (w : List γ) (i : I) (hi : i∈U) : A.evalFrom i w∈U := by
    induction w generalizing i with
    | nil => exact hi
    | cons b w ih => exact ih _ (st _ hi b)
  obtain ⟨u,hu⟩ := pos
  obtain ⟨d,hd⟩ := start
  have step (j : ℕ) (hj : j< m) : Y j⊂Y (j+1) := by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
      exact (mem _ _).mpr ⟨w,by omega,hit⟩
    intro back
    have keep : Closed A (Y j)ᶜ := by
      intro i hi b
      apply mem_compl.mpr
      intro h
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp h
      exact mem_compl.mp hi (back ((mem _ _).mpr ⟨b::w,by simp;omega,hit⟩))
    have yes : u∈(Y j)ᶜ := by
      apply mem_compl.mpr
      intro contra
      obtain ⟨w,_,hit⟩ := (mem _ _).mp contra
      exact mem_compl.mp (sub hit) (stay w u hu)
    have proper : (Y j)ᶜ≠univ := by
      intro eq
      exact mem_compl.mp (show d∈(Y j)ᶜ from eq ▸ mem_univ d) (inside j hd)
    rcases only _ ⟨u,yes⟩ proper keep with eq|eq
    · have eq' : Y j=Uᶜ := by rw [←eq,compl_compl]
      exact (not_le.mpr room) (eq' ▸ card_le_card (cover j hj.le))
    · rw [eq] at yes
      exact mem_compl.mp yes hu
  have grow (j : ℕ) (hj : j≤ m) : D.card+j≤(Y j).card := by
    induction j with
    | zero => simpa only [Nat.add_zero] using card_le_card (inside 0)
    | succ j ih =>
      have small := ih (by omega)
      have large := card_lt_card (step j (by omega))
      omega
  exact (not_le.mpr diff) ((grow m le_rfl).trans (card_le_card (cover m le_rfl)))

theorem avoidCore {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : X.card<Uᶜ.card)
    (diff : X.card<D.card+4) :
    ∃ w : List γ,w.length≤4 ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) :=
  avoidBy A perm U pos st only D X sub start room 4 diff

end LongReturns.SplitWindow

/- A cheap closed subset of a collapsed pair forces a useful common
core outside it. Translate away from the core before the next compression. -/
namespace LongReturns.SplitWindow
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth

theorem outside {I : Type*} [Fintype I] [DecidableEq I]
    (R : I→I→Prop) (x y : I) (xy : x≠y) (edge : R x y)
    (j : ℕ) (cap : ∀ X : Finset I,Independent R X → X.card≤j)
    (Y : Finset I) (yc : Y.card=j) (yi : Independent R Y) :
    ∃ D : Finset I, D⊆({x,y} : Finset I)ᶜ ∧ 2*j≤D.card+Fintype.card I ∧
      ∀ X : Finset I,X.card=j → Independent R X → D⊆X := by
  classical
  let F := univ.filter (fun X : Finset I => X.card=j ∧ Independent R X)
  have good (X : Finset I) (hX : X∈F) := (mem_filter.mp hX).2
  obtain ⟨C,V,core,whole,sz⟩ := hajnal R j cap F ⟨Y,mem_filter.mpr ⟨mem_univ _,yc,yi⟩⟩ good
  have common (X : Finset I) (hc : X.card=j) (ind : Independent R X) : C⊆X :=
    fun i hi => (core i).mp hi X (mem_filter.mpr ⟨mem_univ _,hc,ind⟩)
  have bound (t : I) (nt : t∉V) : V.card<Fintype.card I := by
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ V,
      fun eq => nt (eq ▸ mem_univ t)⟩)
    rwa [card_univ] at h
  have sub (i : I) (hi : i∈C) : i∈V := (whole i).mpr
    ⟨Y,mem_filter.mpr ⟨mem_univ _,yc,yi⟩,common Y yc yi hi⟩
  by_cases xc : x∈C
  · have miss : y∉V := by
      intro hy
      obtain ⟨X,hX,hy⟩ := (whole y).mp hy
      exact (good _ hX).2 _ ((core x).mp xc X hX) _ hy xy edge
    refine ⟨C.erase x,?_,?_,fun X hc ind => (erase_subset _ _).trans (common X hc ind)⟩
    · intro i hi
      obtain ⟨ne,ic⟩ := mem_erase.mp hi
      exact mem_compl.mpr (by simp [ne,show i≠y from fun eq => miss (eq ▸ sub i ic)])
    · have := bound _ miss
      rw [card_erase_of_mem xc]
      omega
  by_cases yc' : y∈C
  · have miss : x∉V := by
      intro hx
      obtain ⟨X,hX,hx⟩ := (whole x).mp hx
      exact (good _ hX).2 _ hx _ ((core y).mp yc' X hX) xy edge
    refine ⟨C.erase y,?_,?_,fun X hc ind => (erase_subset _ _).trans (common X hc ind)⟩
    · intro i hi
      obtain ⟨ne,ic⟩ := mem_erase.mp hi
      exact mem_compl.mpr (by simp [ne,show i≠x from fun eq => miss (eq ▸ sub i ic)])
    · have := bound _ miss
      rw [card_erase_of_mem yc']
      omega
  refine ⟨C,?_,sz.trans (Nat.add_le_add_left V.card_le_univ _),common⟩
  intro i hi
  exact mem_compl.mpr (by simp [show i≠x from fun eq => xc (eq ▸ hi),show i≠y from fun eq => yc' (eq ▸ hi)])

variable {α Q : Type}

theorem rise (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (j : ℕ) (more : r<2*j) (size : j+3≤r)
    (B : ℕ) (prev : Turn M e (j+1) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    Turn M e j (B+(r-j+1)*(l+1)) := by
  classical
  let R (u v : Fin r) := ∃ (t : List α) (g : Fin r→Fin r),t.length≤B ∧
    (∀ i,M.evalFrom (e i) t=e (g i)) ∧ g u=g v
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤j := by
    by_contra! fail
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show j+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,t,ht,ne,eq⟩ := prev Y sz
    exact ind _ (sub hi) _ (sub ht) ne ⟨w,f,wl,act,eq⟩
  let A := action M e c l
  have inj (b : Letter α l) : Function.Injective (fun i => A.step i b) := perm b.val b.property
  intro X xc
  obtain ⟨w,wl,move⟩ : ∃ w : List (Letter α l),w.length≤r-j+1 ∧
      ¬Independent R (X.image (fun i => A.evalFrom i w)) := by
    by_cases ind : Independent R X
    swap
    · exact ⟨[],by simp,by simpa using ind⟩
    obtain ⟨D,out,ds,common⟩ := outside R x y xy ⟨h,s,hl,gate,hit⟩ j cap X xc ind
    rw [Fintype.card_fin] at ds
    have small := (card_le_card sub).trans (card_pair xy).le
    have room : X.card<Uᶜ.card := by rw [card_compl,Fintype.card_fin];omega
    obtain ⟨w,wl,avoid⟩ := avoidBy A inj U pos st only D X
      (fun i hi => mem_compl.mpr (fun ii => mem_compl.mp (out hi) (sub ii)))
      (card_pos.mp (by omega)) room (r-j+1) (by omega)
    refine ⟨w,wl,fun ind => avoid (common _ ?_ ind)⟩
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A inj w
    simp only [hp,card_image_of_injective _ p.injective,xc]
  have costBound (w : List (Letter α l)) : cost fee w≤w.length*(l+1) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have cheap : fee b≤l+1 := Nat.add_le_add_right b.property 1
      simp only [cost_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨z,zl,act⟩ := realize M a e c entry l w
  have bound := zl.trans ((costBound w).trans (Nat.mul_le_mul_right (l+1) wl))
  unfold Independent at move
  push Not at move
  obtain ⟨u,hu,v,hv,ne,t,g,tl,ag,eq⟩ := move
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  refine ⟨z++t,fun i => g (A.evalFrom i w),by rw [List.length_append];omega,?_,
    i,hi,q,hq,fun h => ne (h ▸ rfl),eq⟩
  intro i
  rw [DFA.evalFrom_of_append,act,ag]

theorem coreLift (M : DFA α Q) (a : α) (r : ℕ) (lo : 7≤r)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (prev : Turn M e (r-2) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    Turn M e (r-3) (B+4*(l+1)) := by
  rw [show (4:ℕ)=r-(r-3)+1 by omega]
  apply rise M a r e c entry l perm U pos st only _ (by omega) (by omega) B _ h hl s gate x y xy hit sub
  rwa [show r-3+1=r-2 by omega]

end LongReturns.SplitWindow

/- When the target edge contains no nonempty cheap orbit, its cheap
preimages alone suffice for the disjoint-edge argument. -/
namespace LongReturns.GenericHoles
open Finset WeightedBallGrowth
variable {γ I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem freeEscape (D : DFA γ I) (p : γ→ℕ) (cheap : γ→Prop)
    (L : ℕ) (cp : ∀ b,cheap b → p b≤L)
    (F : Finset I) (forbid : F.card=2)
    (free : ∀ X : Finset I,X.Nonempty → X⊆F → Stable D cheap X → False)
    (i : I) : ∃ w : List γ,cost p w≤2*L ∧ D.evalFrom i w∉F := by
  by_contra! trap
  have here : i∈F:=trap [] (by simp)
  have ex : ∃ a,cheap a ∧ D.step i a≠i:=by
    by_contra! fixed
    refine free {i} (by simp) (singleton_subset_iff.mpr here) ?_
    intro x hx a ha
    rw [mem_singleton.mp hx,fixed a ha]
    simp
  obtain ⟨a,ca,diff⟩:=ex
  have there : D.step i a∈F:=trap [a] (by simp;have:=cp _ ca;omega)
  have pair : F={D.step i a,i} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,here,there])
    rw [card_pair diff,forbid]
  apply free F ⟨i,here⟩ le_rfl
  intro x hx b cb
  have := cp b cb
  rw [pair] at hx
  rcases mem_insert.mp hx with rfl|eq
  · exact trap [a,b] (by simp;have:=cp _ ca;omega)
  · rw [mem_singleton.mp eq]
    exact trap [b] (by simp;omega)

theorem noCommon (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (nI : 5≤Fintype.card I) (p : γ→ℕ) (cheap : γ→Prop)
    (L K : ℕ) (lk : L≤K) (cp : ∀ b,cheap b → p b≤L) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List γ, D.evalFrom i w=j)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2)
    (free : ∀ X : Finset I,X.Nonempty → X⊆F → Stable D cheap X → False) :
    ∃ w : List γ,cost p w≤K+4*L ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F := by
  classical
  by_contra! blocked
  have grows:=grow D p cheap L K lk cp fp reach chain
  let A (w : List γ) := H.image (fun i => D.evalFrom i w)
  let B (E : Finset I) := ∃ v : List γ,cost p v≤2*L ∧ pre D F v=E
  have cross (u : List γ) (ul : cost p u≤K+2*L) (E : Finset I) (hE : B E) : ¬Disjoint (A u) E:=by
    obtain ⟨v,vl,rfl⟩:=hE
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by rw [cost_append];omega))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have ac (w : List γ) : (A w).card=2:=by
    obtain ⟨q,hq⟩:=eval_perm D perm w
    simp only [A,hq,card_image_of_injective _ q.injective,holes]
  have bc (E : Finset I) (h : B E) : E.card=2:=by
    obtain ⟨v,_,rfl⟩:=h
    rw [pre_card D perm,forbid]
  have none (i : I) : ∃ E,B E ∧ i∉E:=by
    obtain ⟨w,wl,out⟩:=freeEscape D p cheap L cp F forbid free i
    exact ⟨_,⟨w,wl,rfl⟩,fun mem => out ((mem_pre _ _ _ _).mp mem)⟩
  have impossible (C : Finset I) (small : C.card≤4)
      (sub : ∀ w : List γ,cost p w≤K+2*L → A w⊆C) : False:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ] at small;omega
    have b:=grows 2 H C (card_pos.mp (by omega)) proper
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have wide (C : Finset I) (cc : C.card≤3) (sub : ∀ E,B E → E⊆C) : False:=by
    apply impossible C (by omega)
    intro u ul x hx
    obtain ⟨y,hy⟩:=card_eq_one.mp (show ((A u).erase x).card=1 by rw [card_erase_of_mem hx,ac])
    obtain ⟨E,hE,ny⟩:=none y
    obtain ⟨z,hz,ze⟩:=not_disjoint_iff.mp (cross u ul E hE)
    by_cases eq : z=x
    · exact eq ▸ sub E hE ze
    have zy : z=y := mem_singleton.mp (show z∈({y}:Finset I) from hy ▸ mem_erase.mpr ⟨eq,hz⟩)
    exact (ny (zy ▸ ze)).elim
  obtain ⟨E,G,hE,hG,dc⟩:=apart B bc ⟨_,[],by simp,rfl⟩ none wide
  apply impossible (E∪G) (by rw [card_union_of_disjoint dc,bc _ hE,bc _ hG])
  exact fun u ul => cover (ac u) dc (cross u ul E hE) (cross u ul G hG)

end LongReturns.GenericHoles

/- A collision edge either allows cheaper motions or contains a closed
short orbit, which can be used to price the next compression. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive SplitWindow
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem separate (M : DFA α Q) (e : I→Q) (c : Q→I) (l k : ℕ) (lk : l≤k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (chain : Two M e c l k)
    (U : Finset I) (pos : U.Nonempty) (propU : U≠univ)
    (st : Stable (action M e c k) (fun u => u.val.length≤l) U) :
    Closed (action M e c l) U ∧
    ∀ T : Finset I,T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ := by
  classical
  let D:=action M e c k
  let p (g : Letter α k):=g.val.length≤l
  refine ⟨fun i hi g => st i hi ⟨g.val,g.property.trans lk⟩ g.property,?_⟩
  intro T tn tp closed
  have ts : Stable D p T:=fun i hi g hg => closed i hi ⟨g.val,hg⟩
  have same (V : Finset I) (vp : V≠univ) (vs : Stable D p V) (meet : (T∩V).Nonempty) : T=V := by
    have both : Stable D p (T∩V) := by
      intro i hi g gl
      have b:=mem_inter.mp hi
      exact mem_inter.mpr ⟨ts i b.1 g gl,vs i b.2 g gl⟩
    have x : T∩V=T := by
      by_contra ne
      exact chain _ _ meet (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,ne⟩) tp both ts
    have y : T∩V=V := by
      by_contra ne
      exact chain _ _ meet (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,ne⟩) vp both vs
    exact x.symm.trans y
  obtain ⟨i,hi⟩:=tn
  by_cases u : i∈U
  · exact Or.inl (same U propU st ⟨i,mem_inter.mpr ⟨hi,u⟩⟩)
  have vs : Stable D p Uᶜ := by
    intro j hj g hg
    exact mem_compl.mpr (fun h => mem_compl.mp hj
      ((reflect M e c l k lk (fun w wl => perm w (wl.trans lk)) U st g.val hg j).mp h))
  have vp : Uᶜ≠univ := by
    obtain ⟨j,hj⟩:=pos
    intro eq
    exact mem_compl.mp (show j∈Uᶜ by rw [eq];simp) hj
  exact Or.inr (same _ vp vs ⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr u⟩⟩)

theorem alternatives (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I) (entry : ∀ q,M.step q a=e (c q))
    (big : 5≤Fintype.card I)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v)) :
    (Turn M e (Fintype.card I-1) (2*(l+1)+(v.length+1)) ∧
     Turn M e (Fintype.card I-2) (min (k+1+4*(l+1)) (toll (k+1) (l+1))+(v.length+1))) ∨
    ∃ (x y : I) (U : Finset I),x≠y ∧ ret M e c v x=ret M e c v y ∧
      U.Nonempty ∧ U⊆{x,y} ∧ Closed (action M e c l) U ∧
      ∀ T : Finset I,T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ := by
  classical
  let D:=action M e c k
  let p (g : Letter α k):=g.val.length≤l
  have cp (g : Letter α k) (hg : p g) : fee g≤l+1 := Nat.add_le_add_right hg 1
  have fp (g : Letter α k) : fee g≤k+1 := Nat.add_le_add_right g.property 1
  have inj (g : Letter α k) : Function.Injective (fun i => D.step i g) := perm g.val g.property
  let s:=ret M e c v
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by
    by_contra! avoid
    exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
  obtain ⟨x,y,xy,hit⟩:=coll
  have ff : ({x,y}:Finset I).card=2 := card_pair xy
  by_cases h : ∃ U : Finset I,U.Nonempty ∧ U⊆{x,y} ∧ Stable D p U
  · obtain ⟨U,pos,sub,st⟩:=h
    have proper : U≠univ := by
      have le:=card_le_card sub
      intro eq
      rw [eq,card_univ] at le
      omega
    obtain ⟨cl,only⟩:=separate M e c l k lk perm chain U pos proper st
    exact Or.inr ⟨x,y,U,xy,hit,pos,sub,cl,only⟩
  have free (X : Finset I) (pos : X.Nonempty) (sub : X⊆{x,y}) (st : Stable D p X) : False :=
    h ⟨X,pos,sub,st⟩
  have gate (i : I) : M.evalFrom (e i) (v++[a])=e (s i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have get:=fromAvoid M e D fee inj (realize M a e c entry k) _ s gate x y xy hit
  simp only [List.length_append,List.length_singleton] at get
  left
  constructor
  · apply get
    intro H hh
    obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by omega)
    obtain ⟨w,wl,out⟩:=GenericHoles.freeEscape D fee p _ cp _ ff free i
    exact ⟨w,wl,by simpa using out⟩
  · by_cases le : k+1+4*(l+1)≤toll (k+1) (l+1)
    · rw [min_eq_left le]
      apply get
      intro H hh
      exact GenericHoles.noCommon D inj big fee p _ _ (by omega) cp fp all chain H _
        (by omega) ff free
    · rw [min_eq_right (by omega)]
      exact (turns M a e c entry big l k lk perm all chain v bad).2
end LongReturns.Window54

/- Reduce a state threshold to a uniform assertion for the
strongly connected case of exact rank. -/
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

/- An odd cycle estimate pays for the last pair without replaying
the entire four-point word. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem finishFive (M : DFA α Q)
    (B5 B4 B3 B2 : ℕ) (p5 : PairIn M 5 B5) (p4 : PairIn M 4 B4)
    (p3 : PairIn M 3 B3) (p2 : PairIn M 2 B2)
    (z : List α) (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤z.length+B5+B4+B3+B2 := by
  obtain ⟨y,yl,yr⟩:=ChromaticFive.drop M _ _ p5 _ rz
  obtain ⟨x,xl,xr⟩:=ChromaticFive.drop M _ _ p4 _ yr
  obtain ⟨t,tl,tr⟩:=ChromaticFive.drop M _ _ p3 _ xr
  obtain ⟨s,sl,sr⟩:=ChromaticFive.drop M _ _ p2 _ tr
  exact ⟨z++y++x++t++s,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using sr),by
    simp only [List.length_append];omega⟩

theorem finishSeven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤8)
    (B7 B5 B4 B3 : ℕ) (p7 : PairIn M 7 B7) (p5 : PairIn M 5 B5) (p4 : PairIn M 4 B4)
    (p3 : PairIn M 3 B3) (z : List α) (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤z.length+2*B5+B4+2*B3+B7+Fintype.card Q := by
  have p2:=OddCycle.eight M hs ge [a] rank _ _ _ p3 p5 p7
  obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z rz
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤k) :
    ∃ u : List α,u.length≤b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card≤k-1 := by
  obtain ⟨u,ul,hu⟩:=ChromaticFive.drop M k B p _ rank
  exact ⟨b++u,by rw [List.length_append];omega,by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu⟩

theorem early (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤8)
    (u7 : List α) (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+96≤13*u7.length+27*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs [a] 6 8 5 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs [a] 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩:=finishSeven M hs ge a rank _ _ _ _ p7 p5 p4 p3 u5 r5
  simp only [List.length_singleton] at l5 wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

/- A single estimate for the two kinds of collision edge. If three
successive compressions return to the eight labels, the five-cycle
can be charged at the local price as well. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def bill (n d A W J : ℕ) := 13*d+4*A+6*W+7*n+12+4*J

theorem ledger (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (e : Fin 8→Q) (c : Q→Fin 8) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (A W J : ℕ) (one : Turn M e 7 (A+(v.length+1))) (two : Turn M e 6 (W+(v.length+1)))
    (last : J=Fintype.card Q-2 ∨ Turn M e 5 (W+(v.length+1)+J)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤bill (Fintype.card Q) v.length A W J := by
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have low : (univ.image (ret M e c v)).card≤7 := by
    have up := (univ.image (ret M e c v)).card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 8)).card := by
      simp only [card_univ,Fintype.card_fin] at up ⊢
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  obtain ⟨u,X,ul,xc,lands⟩:=continueAt M e 7 _ (by decide) one (a::(v++[a])) _ low
    (fun q => ⟨_,mem_image_of_mem _ (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  have six : (univ.image (fun q => M.evalFrom q u)).card≤6 := by
    have sub : univ.image (fun q => M.evalFrom q u) ⊆ X.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := lands q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans xc)
  have cast1 : Turn M e (Fintype.card (Fin 8)-1) (A+(v.length+1)) := by simpa using one
  have cast2 : Turn M e (Fintype.card (Fin 8)-2) (W+(v.length+1)) := by simpa using two
  obtain ⟨z,zl,z5⟩:=prefixCost M a e c entry (by decide) _ _ gate bad _ _ cast1 cast2
  simp only [Fintype.card_fin] at z5
  have p5:=LowWord.localPrice M hs [a] 5 8 (by decide) (by decide) (by decide) e c entry onto _ two
  simp only [List.length_cons,List.length_nil,List.length_append] at ul zl
  rcases last with eq|three
  · have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank.le _ p5
    have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) six _ p4
    have p2:=OddCycle.eightLocal M hs e c [a] entry _ _ (A+(v.length+1)) p3 p5 (by
      intro T tc
      obtain ⟨w,f,wl,app,i,hi,j,hj,ne,hit⟩:=one T tc
      exact ⟨i,hi,j,hj,ne,w,wl,by rw [app,app,hit]⟩)
    obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z z5
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by unfold bill;omega⟩
  · have p4:=LowWord.localPrice M hs [a] 4 8 (by decide) (by decide) (by decide) e c entry onto _ three
    have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) six _ p4
    have p2:=OddCycle.eightTurns M hs e c [a] entry _ _ _ p3 three one
    obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z z5
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by unfold bill;omega⟩

def freeBill (n d K L : ℕ) := bill n d (2*L) (min (K+4*L) (toll K L)) (n-2)
def closedBill (n d K L : ℕ) := bill n d (K+L) (toll K L) (min (n-2) (4*L))

theorem lateBill (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (e : Fin 8→Q) (c : Q→Fin 8) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤ max (freeBill (Fintype.card Q) v.length (k+1) (l+1))
        (closedBill (Fintype.card Q) v.length (k+1) (l+1)) := by
  have run:=ledger M hs ge a rank e c onto entry v bad
  rcases alternatives M a e c entry (by decide) l k lk perm all chain v bad with good|closed
  · simp only [Fintype.card_fin] at good
    obtain ⟨w,hw,wl⟩:=run _ _ _ good.1 good.2 (Or.inl rfl)
    exact ⟨w,hw,le_max_of_le_left wl⟩
  obtain ⟨x,y,U,xy,hit,pos,sub,st,only⟩:=closed
  obtain ⟨one,two⟩:=turns M a e c entry (by decide) l k lk perm all chain v bad
  simp only [Fintype.card_fin] at one two
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have three:=SplitWindow.coreLift M a 8 (by decide) e c entry l (fun w h => perm _ (h.trans lk))
    U pos st only _ two _ (by simp) _ gate x y xy hit sub
  obtain ⟨w,hw,wl⟩:=run _ _ (min (Fintype.card Q-2) (4*(l+1))) one two (by
    by_cases le : Fintype.card Q-2≤4*(l+1)
    · exact Or.inl (min_eq_left le)
    · rw [min_eq_right (by omega)];exact Or.inr three)
  exact ⟨w,hw,le_max_of_le_right wl⟩
end LongReturns.Window54

/- The two branches of near-window compression must retain their own
rank-six prefixes. The final pair uses a separate seven-point price. -/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem middle31 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 8→Q) (c : Q→Fin 8) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=31 ∧ 11≤v.length ∧ v.length≤12) ∨
      (Fintype.card Q=32 ∧ v.length=13))
    (finish : ∀ (_rank8 : (univ.image (fun q => M.step q a)).card≤8) (B7 B5 B4 B3 : ℕ),
      PairIn M 7 B7 → PairIn M 5 B5 → PairIn M 4 B4 → PairIn M 3 B3 →
      ∀ z5 : List α, (univ.image (fun q => M.evalFrom q z5)).card≤5 →
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤z5.length+2*B5+B4+2*B3+B7+Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 8) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 31≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<8+3*l ∧ n<8+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+6)+1+2*(j+1)+(d+1)≤C ∧ n-(m+7)+1+2*(j+1)+(n-7+1+1+(d+1))≤C ∧
      3*(d+2+A)+6*(A+n-4)+11*n+(n+d-4)≤(n-1)^2+12 ∧
      3*(d+2+(n+d-4))+6*C+11*n+(n+d-4)≤(n-1)^2+12:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,hv⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,8,10,32,63,by decide⟩
      · exact ⟨2,8,11,34,59,by decide⟩
    · rw [q,hv]
      exact ⟨1,9,12,37,59,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤7:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 8)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 8))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤7:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤8:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 7 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤6 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 7 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p7:=start M hs u 7 (by decide) (by omega) ru
  have result (t Y : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤6)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p5 : PairIn M 5 (t+n-2))
      (budget : 3*Y+6*t+11*n+(n+d-4)≤(n-1)^2+12) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2:=by
    have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p5
    have p3:=reuse M hs y 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) ry _ p4
    obtain ⟨w,hw,b⟩:=finish ra _ _ _ _ p7 p5 p4 p3 _ rz
    simp only [List.length_singleton] at b
    exact ⟨w,hw,by change w.length≤(n-1)^2;omega⟩
  rcases one with fast|held
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 6 8 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 6 _ p _ ry
    refine result (A+n-4) (d+2+A) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    have p:=LowWord.localPrice M hs [a] 5 8 (by decide) (by decide) (by decide) e c entry onto C held
    refine result C (d+2+(n+d-4)) y z ry rz (by omega) (by omega) ?_ bigB
    intro f fi
    obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
    exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩

end LongReturns.NearWindow

/- Rank at most eight from 31 states on all synchronizing tables. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fit (n d K L : ℕ) (ge : 8≤n) (lk : L≤K) (pos : 1≤L)
    (phys : 2*K+L≤n-2) (window : d+L≤n-5) :
    max (freeBill n d K L) (closedBill n d K L) ≤ cap 31 n := by
  have floor : (if n<31 then 899 else 900+60*(n-31))≤cap 31 n := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 31 n (by decide) (by omega)
  apply le_trans _ floor
  simp only [freeBill,closedBill,bill,toll]
  by_cases x : L≤7 <;> split <;> omega

theorem strongEight (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 31 (Fintype.card Q) := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,r7⟩:=OrbitWindow.first M hs a 8 (by decide) rank
  by_cases late : (Fintype.card Q-8)/2+1<v.length
  · obtain ⟨l,k,lk,small,tr,two,phys,win⟩:=jointMenu M reach e c v bad earlier
      (by simpa using vd) (by simpa using late)
    simp only [Fintype.card_fin] at phys win
    obtain ⟨w,hw,wl⟩:=lateBill M hs ge a rank e c onto entry v bad l k lk
      (fun u ul => earlier u (ul.trans_lt small)) tr two
    exact ⟨w,hw,wl.trans (fit _ _ _ _ ge (by omega) (by omega) (by omega) (by omega))⟩
  obtain ⟨w,hw,wl⟩:=early M hs ge a rank.le _ r7
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 31 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : (Fintype.card Q=31 ∧ 11≤v.length ∧ v.length≤12) ∨
      (Fintype.card Q=32 ∧ v.length=13) := by
    by_cases sm : Fintype.card Q<31
    · rw [cap,if_pos sm] at cheap
      omega
    have b:=line 31 (Fintype.card Q) (by decide) (by omega)
    omega
  obtain ⟨z,hz,zl⟩:=NearWindow.middle31 M hs a reach e c ei onto entry v bad earlier cases
    (finishSeven M hs ge a)
  exact ⟨z,hz,by rw [cap,if_neg (by omega)];exact zl⟩

theorem eightFrom31 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 31≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 8 31 27 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongEight D h a) ?_
  intro I _ _ D h r m
  obtain ⟨w,hw,wl⟩:=OddPrices.seven D h m [a] r
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

/- Close all nine stated triples and give an unconditional 34-state
price that also pays to enter a proper terminal component. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem strong34 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (n : Fintype.card Q=34) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1030 := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,r7⟩:=OrbitWindow.first M hs a 8 (by decide) rank
  by_cases late : 14<v.length
  · obtain ⟨l,k,lk,small,tr,two,phys,win⟩:=jointMenu M reach e c v bad earlier
      (by simpa using vd) (by simp;omega)
    simp only [Fintype.card_fin] at phys win
    obtain ⟨w,hw,wl⟩:=lateBill M hs (by omega) a rank e c onto entry v bad l k lk
      (fun u ul => earlier u (ul.trans_lt small)) tr two
    simp only [freeBill,closedBill,bill,toll] at wl
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=early M hs (by omega) a rank.le _ r7
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

theorem at34 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (n : Fintype.card Q=34) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1030 := by
  refine RankSplice.assemble M hs a 8 34 n rank
    (fun m => if m=34 then 1030 else cap 31 m) (fun m => 27*m) 1030 ?_ ?_
    (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h r reach ge
    split
    · exact strong34 D h a r reach (by assumption)
    · exact strongEight D h a r reach ge
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=OddPrices.seven D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro m lt _
    have top:=Nat.pow_le_pow_left (show m-1≤32 by omega) 2
    unfold cap
    split_ifs <;> omega
  · intro m lt _
    omega
end LongReturns.Window54

/- The joint radii keep every late branch on at most twenty states
within the budget of a proper terminal component. -/
namespace LongReturns.Window54
open Finset OrbitWindow ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem numeric (n d K L : ℕ) (lo : 7≤n) (hi : n≤20) (lk : L≤K) (_pos : 1≤L)
    (phys : 2*K+L≤n-1) (window : d+L≤n-4) :
    6*(d+1)+K+L+3*toll K L+3*n+lastFee n (d+1) K L≤361 := by
  unfold toll lastFee
  by_cases l : L≤6 <;> omega

theorem sevenSmallLate (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 7≤Fintype.card Q)
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6)
    (hi : Fintype.card Q≤20) (vd : v.length≤Fintype.card Q-7+1)
    (late : (Fintype.card Q-7)/2+1<v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤360 := by
  obtain ⟨l,k,le,kd,all,chain,phys,win⟩:=jointMenu M reach e c v bad earlier
    (by simpa using vd) (by simpa using late)
  simp only [Fintype.card_fin] at phys win
  have upper:=numeric (Fintype.card Q) v.length (k+1) (l+1) ge hi (by omega)
    (by omega) (by omega) (by omega)
  have perm (u : List α) (h : u.length≤k) := earlier u (lt_of_le_of_lt h kd)
  obtain ⟨⟨z,zl,rz⟩,p4⟩:=bounds M hs a 7 (by decide) e c entry onto _ k le perm all chain v bad
  have p3:=reuse M hs (a::(v++[a])) 3 6 1 (by decide) (by omega) (by decide) (by decide)
    (by decide) r6 _ p4
  have p2:=tail M a e c entry _ k le perm all chain v bad kd ge
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 4 _ p4 _ rz
  obtain ⟨t,tl,rt⟩:=ChromaticFive.drop M 3 _ p3 _ ru
  obtain ⟨w,wl,rw⟩:=ChromaticFive.drop M 2 _ p2 _ rt
  exact ⟨z++u++t++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rw),by
    simp only [List.length_append,List.length_cons,List.length_nil] at tl ⊢
    omega⟩

end LongReturns.Window54

/- In a nontransitive return window a cross edge improves the last
pair, while the lack of such an edge improves the last triple. -/
namespace LongReturns.Window54
open Finset WeightedBallGrowth ChromaticFive SplitWindow OrbitWindow SaturatedRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem cut (M : DFA α Q) (e : I→Q) (c : Q→I)
    (k m : ℕ) (km : k≤ m)
    (perm : ∀ u : List α,u.length ≤ m → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c m) :
    ∃ U : Finset I,U.Nonempty ∧ Uᶜ.Nonempty ∧ U.card≤3 ∧
      Stable (action M e c k) (fun u => u.val.length≤k) U := by
  obtain ⟨U,pos,neg,st⟩ := OrbitWindow.partition M e c m k miss
  by_cases small : U.card≤3
  · exact ⟨U,pos,neg,small,fun i hi g gl => st _ hi g (gl.trans km)⟩
  refine ⟨Uᶜ,neg,by simpa using pos,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]
    omega
  intro i hi g gl
  apply mem_compl.mpr
  exact fun h => mem_compl.mp hi ((OrbitWindow.reflect M e c k k le_rfl
    (fun u hu => perm u (hu.trans km)) U (fun j hj b bl => st j hj b (bl.trans km)) g.val gl i).mp h)

omit [DecidableEq Q] in
private theorem crossing (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (chain : Two M e c k k)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty) (small : U.card≤3)
    (st : Stable (action M e c k) (fun u => u.val.length≤k) U)
    (B : ℕ) (p3 : PairIn M 3 (B+11*(k+1))) (hit : Cross M e B U) :
    PairIn M 2 (B+11*(k+1)+Fintype.card Q) := by
  have across := fill M a e c entry k perm chain U pos neg st B hit
  have ub : U.card*Uᶜ.card-1≤11 := by
    rw [card_compl,Fintype.card_fin]
    interval_cases hU : U.card <;> decide
  obtain ⟨X,sub,left,right⟩ := twoParts M e ei _ p3 U small
  exact pairSign M hs reach a e c onto entry _ U pos X sub left right
    (fun i hi j hj => inc (across i hi j hj) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ub) _))

omit [DecidableEq Q] in
private theorem silent (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (p4 : PairIn M 4 B) (no : ¬Cross M e B U) :
    PairIn M 3 (B+Fintype.card Q) := by
  rcases oneSide M e ei _ p4 U no with left|right
  · exact threeCost M hs reach a e c ei onto entry B p4 U pos left no
  apply threeCost M hs reach a e c ei onto entry B p4 Uᶜ neg right
  rintro ⟨x,hx,y,hy,h⟩
  exact no ⟨y,by simpa using hy,x,hx,Cheap.symm h⟩

omit [DecidableEq Q] in
private theorem noEdge (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 2≤Fintype.card Q)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q)) (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (p3 : PairIn M 3 B) (no : ¬Cross M e B U) :
    PairIn M 2 (B+Fintype.card Q) := by
  classical
  have right := otherSide M e ei B p3 U pos no
  have left : Clique M e B U := by
    have no' : ¬Cross M e B Uᶜ := by
      rintro ⟨x,hx,y,hy,h⟩
      exact no ⟨y,by simpa using hy,x,hx,Cheap.symm h⟩
    simpa using otherSide M e ei B p3 Uᶜ neg no'
  let col (i : I) : Fin 2 := if i∈U then 0 else 1
  have ok (i j : I) (h : col i=col j) : Cheap M B (e i) (e j) := by
    by_cases x : i∈U <;> by_cases y : j∈U
    · exact left _ x _ y
    · simp [col,x,y] at h
    · simp [col,x,y] at h
    · exact right _ (mem_compl.mpr x) _ (mem_compl.mpr y)
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col B ok
  exact relax two (by simp only [List.length_singleton];omega)

private theorem chain2 (M : DFA α Q)
    (hi : Fintype.card Q≤20) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (perm : ∀ u : List α,u.length≤6 → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c 6) : Two M e c 2 2 := by
  intro X Y nx xy py sx sy
  obtain ⟨x,hx⟩ := nx
  have hy := xy.1 hx
  have inf := SplitWindow.inherit M reach e c ei onto 2 6 (by decide)
    (by rw [Fintype.card_fin];omega) perm miss
  have xp : X≠univ := fun h => py (eq_univ_of_forall (fun j => xy.1 (h ▸ mem_univ j)))
  rcases (inf Y ⟨x,hy⟩ py (fun i h g => sy i h g g.property)).2.2
    X ⟨x,hx⟩ xp (fun i h g => sx i h g g.property) with h|h
  · exact xy.2 h.ge
  · exact mem_compl.mp (show x∈Yᶜ by rw [←h];exact hx) hy

private theorem payoff (M : DFA α Q)
    (v : List α) (small : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (B C D E : ℕ) (p5 : PairIn M 5 B) (p4 : PairIn M 4 C)
    (p3 : PairIn M 3 D) (p2 : PairIn M 2 E) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤v.length+B+C+D+E := by
  obtain ⟨z,zl,hz⟩ := drop M 5 _ p5 _ small
  obtain ⟨r,rl,hr⟩ := drop M 4 _ p4 _ hz
  obtain ⟨s,sl,hh⟩ := drop M 3 _ p3 _ hr
  obtain ⟨p,pl,hp⟩ := drop M 2 _ p2 _ hh
  refine ⟨v++z++r++s++p,sync_of_one M
    (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hp),?_⟩
  simp only [List.length_append]
  omega

set_option maxHeartbeats 2200000 in
theorem sevenMid20 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (lo : 19≤Fintype.card Q) (hi : Fintype.card Q≤20)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 7 → Q) (c : Q → Fin 7) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (vlo : 6≤v.length) (vhi : v.length≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+341 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 7) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤6:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 7)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 7))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤6:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤7:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have ul : u.length=v.length+2 := by simp [u,h]
  let m := v.length-1
  have ml : 5≤ m := by unfold m;omega
  have mh : m≤6 := by unfold m;omega
  have mp (t : List α) (ht : t.length≤ m) := earlier t (by unfold m at ht;omega)
  have p₅ (t : List α) (ht : t.length≤5) := mp t (by omega)
  by_cases tr : Trans M e c m
  · have ch := thirds M reach e c 5 m ml (by rw [Fintype.card_fin];omega) p₅
    have cheap := (turns M a e c entry (by decide) 5 m ml mp tr ch v bad).1
    rw [Fintype.card_fin] at cheap
    have one : Turn M e 6 21 := NearWindow.loosen cheap (by omega)
    obtain ⟨y,X,yl,xc,xs⟩ := continueAt M e 6 _ (by decide) one u R low lands
    have ry : (univ.image (fun q => M.evalFrom q y)).card≤5 := by
      have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
        intro p hp
        obtain ⟨q,_,rfl⟩:=mem_image.mp hp
        obtain ⟨i,hi,eq⟩:=xs q
        exact mem_image.mpr ⟨_,hi,eq.symm⟩
      exact (card_le_card sub).trans (card_image_le.trans xc)
    have p5 := LowWord.localPrice M hs [a] 5 7 (by decide) (by decide) (by decide) e c entry onto _ one
    have p4 := LowWord.Reuse.reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) ra _ p5
    have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega) (by decide)
      (by decide) (by decide) ru _ p4
    have p2 := OddCycle.six M hs (by omega) u ru _ _ p3 p5
    obtain ⟨w,hw,wl⟩ := payoff M y ry _ _ _ _ p5 p4 p3 p2
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  have p6 := LowWord.Reuse.start M hs u 6 (by decide) (by omega) ru
  have p5 := LowWord.Reuse.reuse M hs [a] 5 7 4 (by decide) (by omega) (by decide)
    (by decide) (by decide) ra _ p6
  have p4 := LowWord.Reuse.reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide)
    (by decide) (by decide) ra _ p5
  have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega) (by decide)
    (by decide) (by decide) ru _ p4
  simp only [List.length_singleton] at p5 p4 p3
  obtain ⟨t,tl,rt⟩ := drop M 6 _ p6 _ ru
  have red : (univ.image (fun q => M.evalFrom q (u++t))).card≤5 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rt
  by_cases early : v.length=6
  · obtain ⟨U,pos,neg,small,st⟩ := cut M e c 5 m ml mp tr
    have ch := thirds M reach e c 5 5 le_rfl (by rw [Fintype.card_fin];omega) p₅
    by_cases hit : Cross M e 59 U
    · have p2 := crossing M hs reach a e c ei onto entry 5 p₅ ch U pos neg small st 59
        (relax p3 (by omega)) hit
      obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 p3 p2
      exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
    have triple := silent M hs reach a e c ei onto entry U pos neg 59 (relax p4 (by omega)) hit
    have p2 := OddCycle.six M hs (by omega) u ru _ _ triple p5
    obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 triple p2
    exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
  have eq : m=6 := by unfold m;omega
  obtain ⟨U,pos,neg,small,st⟩ := cut M e c 2 m (by omega) mp tr
  rw [eq] at mp tr
  have ch := chain2 M hi reach e c ei onto mp tr
  by_cases hit : Cross M e 80 U
  · have p2 := crossing M hs reach a e c ei onto entry 2 (fun w h=>p₅ w (by omega)) ch
      U pos neg small st 80 (relax p3 (by omega)) hit
    obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 p3 p2
    exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
  have no : ¬ Cross M e 60 U := by
    rintro ⟨x,hx,y,hy,h⟩
    exact hit ⟨x,hx,y,hy,inc h (by decide)⟩
  have triple' := silent M hs reach a e c ei onto entry U pos neg 60 (relax p4 (by omega)) no
  have p2 := noEdge M hs (by omega) a e c ei entry U pos neg 80 (relax triple' (by omega)) hit
  obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 triple' p2
  exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
end LongReturns.Window54

/- A square bound from 20 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongSeven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 20 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<20 then 360 else 361+38*(Fintype.card Q-20))≤cap 20 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 20 _ (by decide) (by omega)
  by_cases big : 21≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact RankSevenFromTwentyOne.square M hs a rank.le big
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 7 (by decide) rank
  by_cases late : (Fintype.card Q-7)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=sevenSmallLate M hs reach a e c entry onto ge v bad earlier small (by omega) vd late
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.sevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 20 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : 19≤Fintype.card Q ∧ Fintype.card Q≤20 ∧ 6≤v.length ∧ v.length≤7 := by
    split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=sevenMid20 M hs a cases.1 cases.2.1 reach e c ei onto entry v bad earlier
    cases.2.2.1 cases.2.2.2
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem sevenFrom20 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 20≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 7 20 17 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongSeven D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.six D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

/- At rank nine, the price of the final pair uses both odd turns
on the nine labels. At rank ten it uses the first one-hole turn.
Both are priced in the same two radii as the actual prefix. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDropOddLate (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

theorem oddStops (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (lo : 6≤r)
    (a : α) (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-r+1) (late : (Fintype.card Q-r)/2+1<v.length) :
    ∃ (K L : ℕ) (x y z : List α),
      2*K+L≤Fintype.card Q-r+6 ∧ v.length+L≤Fintype.card Q-r+3 ∧
      (univ.image (fun q => M.evalFrom q [a])).card≤r ∧
      x.length≤v.length+2 ∧ (univ.image (fun q => M.evalFrom q x)).card≤r-1 ∧
      y.length≤2*v.length+3+K+L ∧ (univ.image (fun q => M.evalFrom q y)).card≤r-2 ∧
      z.length≤3*v.length+4+K+L+toll K L ∧ (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      PairIn M (r-3) (toll K L+(v.length+1)+1+(Fintype.card Q-(r-5))) ∧
      Turn M e (r-1) (K+L+(v.length+1)) ∧
      Turn M e (r-2) (toll K L+(v.length+1)) := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];exact hi) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,zr⟩,p⟩ := bounds M hs a r lo e c entry onto l k lk good tr two v bad
  let X := univ.image (ret M e c v)
  have low : X.card≤r-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin r)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,second⟩ := turns M a e c entry (by simp;omega) l k lk good tr two v bad
  rw [Fintype.card_fin] at first second
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (r-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin r))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  refine ⟨k+1,l+1,x,y,z,by omega,by omega,?_,xl.le,(project _ _ lands).trans low,
    by omega,(project _ _ landsY).trans (by omega),by omega,zr,p,first,second⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

private theorem closeOddLate (M : DFA α Q) (u : List α)
    (r4 : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (B C D : ℕ) (p4 : PairIn M 4 B) (p3 : PairIn M 3 C) (p2 : PairIn M 2 D) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤u.length+B+C+D := by
  obtain ⟨u3,l3,r3⟩:=afterDropOddLate M 4 _ p4 u r4
  obtain ⟨u2,l2,r2⟩:=afterDropOddLate M 3 _ p3 u3 r3
  obtain ⟨w,wl,rw⟩:=afterDropOddLate M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M rw,by omega⟩

theorem sevenNine (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (B C D E : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (t7 : Turn M e 7 D) (t9 : Turn M e 9 E) :
    PairIn M 2 (B+C+D+E+[a].length+Fintype.card Q-1) := by
  have s:=OddCycle.pull M e _ _ (OddCycle.sixPaint M _ _ p3 p5)
  have t:=OddCycle.turnStep M e 6 _ _ (by decide) s t7
  have u:=OddCycle.turnStep M e 8 _ _ (by decide) t t9
  exact OddCycle.pay M hs e c [a] entry _ (fun X h => u X (by omega))

set_option maxHeartbeats 1000000 in
theorem nineOddLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+787≤244*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r9,xl,rx,yl,ry,zl,rz,p6,_,seven⟩ :=
    oddStops M hs reach 9 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDropOddLate M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) r9 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDropOddLate M 5 _ p5 z5 r5
  have p4 := reuse M hs x 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  have nine : Turn M e 9 (v.length+1):=by
    intro V hv
    have eq : V=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hv])
    subst V
    refine ⟨v++[a],ret M e c v,by simp,?_,?_⟩
    · intro i;rw [DFA.evalFrom_of_append];exact entry _
    · by_contra! no
      exact bad (fun x y h => by by_contra ne;exact no x (mem_univ _) y (mem_univ _) ne h)
  have p2:=sevenNine M hs a e c entry _ _ _ _ p3 p5 seven nine
  obtain ⟨w,hw,wl⟩ := closeOddLate M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤20*v.length+3*(K+L)+10*toll K L+17*Fintype.card Q-2 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1000000 in
theorem tenOddLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1379≤351*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r10,xl,rx,yl,ry,zl,rz,p7,nine,_⟩ :=
    oddStops M hs reach 10 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDropOddLate M 7 _ p7 z rz
  have p6 := reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p7
  obtain ⟨z5,l5,r5⟩ := afterDropOddLate M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDropOddLate M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  have u:=OddCycle.pull M e _ _ (OddCycle.eightPaint M _ _ _ p3 p5 p7)
  have p2:=OddCycle.pay M hs e c [a] entry _ (OddCycle.turnStep M e 8 _ _ (by decide) u nine)
  obtain ⟨w,hw,wl⟩ := closeOddLate M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at l5 l4 wl
  have price : w.length≤26*v.length+7*(K+L)+13*toll K L+27*Fintype.card Q-25 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

end LongReturns.OrbitWindow

/- Sharpen the odd-cycle bills by reusing a three-hole turn on the
closed branch, or the cheap disjoint-edge estimate otherwise. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def adjustment (n r K L A W J : ℕ) :=
  (A=2*L ∧ W=min (K+4*L) (toll K L) ∧ J=n-(r-6)) ∨
  (A=K+L ∧ W=toll K L ∧ J=min (n-(r-6)) (4*L))

set_option maxHeartbeats 1400000 in
theorem extraStops (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (lo : 9≤r) (ge : r≤Fintype.card Q)
    (a : α) (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-r+1) (late : (Fintype.card Q-r)/2+1<v.length) :
    ∃ (K L A W J : ℕ) (x y z : List α),
      2*K+L≤Fintype.card Q-r+6 ∧ v.length+L≤Fintype.card Q-r+3 ∧
      adjustment (Fintype.card Q) r K L A W J ∧
      (univ.image (fun q => M.evalFrom q [a])).card≤r ∧
      x.length≤v.length+2 ∧ (univ.image (fun q => M.evalFrom q x)).card≤r-1 ∧
      y.length≤2*v.length+3+A ∧ (univ.image (fun q => M.evalFrom q y)).card≤r-2 ∧
      z.length≤3*v.length+4+A+W ∧ (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      PairIn M (r-3) (W+(v.length+1)+1+(Fintype.card Q-(r-5))) ∧
      PairIn M (r-4) (W+(v.length+1)+J+1+(Fintype.card Q-(r-7))) ∧
      Turn M e (r-1) (A+(v.length+1)) ∧
      Turn M e (r-2) (W+(v.length+1)) := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];exact hi) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  let X := univ.image (ret M e c v)
  have low : X.card≤r-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin r)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  have choose : ∃ A W J : ℕ,adjustment (Fintype.card Q) r (k+1) (l+1) A W J ∧
      Turn M e (r-1) (A+(v.length+1)) ∧ Turn M e (r-2) (W+(v.length+1)) ∧
      (J=Fintype.card Q-(r-6) ∨ Turn M e (r-3) (W+(v.length+1)+J)):=by
    rcases alternatives M a e c entry (by simp;omega) l k lk good tr two v bad with free|held
    · simp only [Fintype.card_fin] at free
      exact ⟨_,_,_,Or.inl ⟨rfl,rfl,rfl⟩,free.1,free.2,Or.inl rfl⟩
    obtain ⟨i,q,U,ne,hit,pos,sub,st,only⟩:=held
    obtain ⟨one,sec⟩:=turns M a e c entry (by simp;omega) l k lk good tr two v bad
    simp only [Fintype.card_fin] at one sec
    have th:=SplitWindow.coreLift M a r (by omega) e c entry l (fun w h => good _ (h.trans lk))
      U pos st only _ sec _ (by simp) _ gate i q ne hit sub
    refine ⟨_,_,_,Or.inr ⟨rfl,rfl,rfl⟩,one,sec,?_⟩
    by_cases h : Fintype.card Q-(r-6)≤4*(l+1)
    · exact Or.inl (min_eq_left h)
    · rw [min_eq_right (by omega)]
      exact Or.inr th
  obtain ⟨A,W,J,which,first,second,last⟩:=choose
  have p : PairIn M (r-3) (W+(v.length+1)+1+(Fintype.card Q-(r-5))):=by
    have t:=second
    rw [show r-2=r-3+1 by omega] at t
    have p:=LowWord.localPrice M hs [a] (r-3) r (by omega) (by omega) (by omega) e c entry onto _ t
    rw [show min (r-3-1) (2*(r-3)+1-r)=r-5 by omega] at p
    exact p
  have q : PairIn M (r-4) (W+(v.length+1)+J+1+(Fintype.card Q-(r-7))):=by
    rcases last with eq|t
    · have pp:=p
      rw [show r-3=r-4+1 by omega] at pp
      have next:=reuse M hs [a] (r-4) r (r-7) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by
          have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e:=by
            intro q h
            obtain ⟨i,_,rfl⟩:=mem_image.mp h
            exact mem_image.mpr ⟨c i,mem_univ _,(entry i).symm⟩
          exact (card_le_card sub).trans (card_image_le.trans (by simp))) _ pp
      simp only [List.length_singleton] at next
      rw [show W+(v.length+1)+1+(Fintype.card Q-(r-5))=W+(v.length+1)+J by omega] at next
      exact next
    · rw [show r-3=r-4+1 by omega] at t
      have next:=LowWord.localPrice M hs [a] (r-4) r (by omega) (by omega) (by omega) e c entry onto _ t
      rw [show min (r-4-1) (2*(r-4)+1-r)=r-7 by omega] at next
      exact next
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (r-1) _ (by omega) first x X low lands
  obtain ⟨z,Z,zl,lowZ,landsZ⟩:=continueAt M e (r-2) _ (by omega) second y Y (by omega) landsY
  have project (w : List α) (W : Finset (Fin r))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  refine ⟨k+1,l+1,A,W,J,x,y,z,by omega,by omega,which,?_,xl.le,(project _ _ lands).trans low,
    by omega,(project _ _ landsY).trans (by omega),by omega,(project _ _ landsZ).trans (by omega),p,q,first,second⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

end LongReturns.OrbitWindow

/- The odd-cycle estimate at the two next boundaries, with the
fourth local price supplied by the two-orbit case distinction. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDropOddEdges (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

private theorem closeOddEdges (M : DFA α Q) (u : List α)
    (r4 : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (B C D : ℕ) (p4 : PairIn M 4 B) (p3 : PairIn M 3 C) (p2 : PairIn M 2 D) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤u.length+B+C+D := by
  obtain ⟨u3,l3,r3⟩:=afterDropOddEdges M 4 _ p4 u r4
  obtain ⟨u2,l2,r2⟩:=afterDropOddEdges M 3 _ p3 u3 r3
  obtain ⟨w,wl,rw⟩:=afterDropOddEdges M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M rw,by omega⟩

private theorem capNine (n d K L A W J : ℕ) (lo : 9≤n) (phys : 2*K+L≤n-9+6)
    (window : d+L≤n-9+3) (which : adjustment n 9 K L A W J) :
    5*(20*d+3*A+10*W+12*n+13+5*J)+772≤239*n := by
  unfold adjustment toll at which
  omega

private theorem capTen (n d K L A W J : ℕ) (lo : 10≤n) (phys : 2*K+L≤n-10+6)
    (window : d+L≤n-10+3) (which : adjustment n 10 K L A W J) :
    26*d+7*A+13*W+21*n-1+6*J+271≤69*n := by
  unfold adjustment toll at which
  omega

set_option maxHeartbeats 1000000 in
theorem nineExtraLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+772≤239*Fintype.card Q := by
  obtain ⟨K,L,A,W,J,x,y,z,phys,window,which,r9,xl,rx,yl,ry,zl,rz,p6,p5,_,seven⟩ :=
    extraStops M hs reach 9 (by decide) lower a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDropOddEdges M 6 _ p6 z rz
  obtain ⟨z4,l4,r4⟩ := afterDropOddEdges M 5 _ p5 z5 r5
  have p4 := reuse M hs x 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  have nine : Turn M e 9 (v.length+1):=by
    intro V hv
    have eq : V=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hv])
    subst V
    refine ⟨v++[a],ret M e c v,by simp,?_,?_⟩
    · intro i;rw [DFA.evalFrom_of_append];exact entry _
    · by_contra! no
      exact bad (fun x y h => by by_contra ne;exact no x (mem_univ _) y (mem_univ _) ne h)
  have p2:=sevenNine M hs a e c entry _ _ _ _ p3 p5 seven nine
  obtain ⟨w,hw,wl⟩ := closeOddEdges M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at wl
  have price : w.length≤20*v.length+3*A+10*W+12*Fintype.card Q+13+5*J := by omega
  have b:=capNine _ _ _ _ _ _ _ lower phys window which
  exact ⟨w,hw,by omega⟩

theorem nineLate47 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (size : Fintype.card Q=47) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=nineExtraLinear M hs reach a e c entry v bad perm hi late (by omega)
  rw [size] at wl ⊢
  exact ⟨w,hw,by norm_num;omega⟩

set_option maxHeartbeats 1000000 in
theorem tenExtraLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+271≤69*Fintype.card Q := by
  obtain ⟨K,L,A,W,J,x,y,z,phys,window,which,r10,xl,rx,yl,ry,zl,rz,p7,p6,nine,_⟩ :=
    extraStops M hs reach 10 (by decide) lower a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDropOddEdges M 7 _ p7 z rz
  obtain ⟨z5,l5,r5⟩ := afterDropOddEdges M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDropOddEdges M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  have u:=OddCycle.pull M e _ _ (OddCycle.eightPaint M _ _ _ p3 p5 p7)
  have p2:=OddCycle.pay M hs e c [a] entry _ (OddCycle.turnStep M e 8 _ _ (by decide) u nine)
  obtain ⟨w,hw,wl⟩ := closeOddEdges M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤26*v.length+7*A+13*W+21*Fintype.card Q-1+6*J := by omega
  have b:=capTen _ _ _ _ _ _ _ lower phys window which
  exact ⟨w,hw,by omega⟩

theorem tenLate68 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (size : Fintype.card Q=68) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad perm hi late (by omega)
  rw [size] at wl ⊢
  exact ⟨w,hw,by norm_num;omega⟩

end LongReturns.OrbitWindow

/- The smaller cases for ranks eleven and nine. Prices for
the odd-cycle estimate and the actual route can use different words. -/
namespace LongReturns.Window54
open Finset ChromaticFive LowWord.Reuse OrbitWindow SaturatedRows NearWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxHeartbeats 2200000 in
theorem elevenMiddle99 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 11≤Fintype.card Q) (n : Fintype.card Q≤99)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 40≤v.length) (hi : v.length≤45) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9491 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 11) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 11 30 39 117 212
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
  have ul : u.length≤47:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤396 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤8 ∧ PairIn M 8 306:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto 117 small
      have q:=reuse M hs [a] 8 11 6 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 212 first large
      have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto 212 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
  obtain ⟨u8,l8,r8,p8⟩:=result
  have p10:=start M hs u 10 (by decide) (by omega) ru
  have p9:=reuse M hs [a] 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p10
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs [a] 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs [a] 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) ru _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) u ru _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  simp only [List.length_singleton] at l6 l5 l4 l3 l2 wl
  exact ⟨w,sync_of_one M hw,by omega⟩

set_option maxHeartbeats 2200000 in
theorem nineMiddle47 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 9≤Fintype.card Q) (n : Fintype.card Q≤47)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 9→Q) (c : Q→Fin 9) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 19≤v.length) (hi : v.length≤20) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2066 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 9) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 3 13 18 54 92
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤8:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 9)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 9))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤8:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 8 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤7 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 8 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length≤22:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤176 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤6 ∧ PairIn M 6 140:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 7 9 (by decide) (by decide) (by decide) e c entry onto 54 small
      have q:=reuse M hs [a] 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 7 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 92 first large
      have p:=LowWord.localPrice M hs [a] 6 9 (by decide) (by decide) (by decide) e c entry onto 92 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
  obtain ⟨z,zl,rz,p6⟩:=result
  obtain ⟨z5,l5,r5⟩ := advanceOdd M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
  obtain ⟨z4,l4,r4⟩ := advanceOdd M 5 _ p5 z5 r5
  have p4 := reuse M hs u 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ru _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  have p8:=start M hs u 8 (by decide) (by omega) ru
  have p7:=reuse M hs [a] 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p8
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 z4 r4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) u ru _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  simp only [List.length_singleton] at l4 l3 l2 wl
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Window54

/- A square bound from 47 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongNine (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=9)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 47 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<47 then 2115 else 2116+92*(Fintype.card Q-47))≤cap 47 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 47 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 9 (by decide) rank
  by_cases late : (Fintype.card Q-9)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=nineExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.nineTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 47 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : Fintype.card Q=47 ∧ 19≤v.length ∧ v.length≤20 := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=nineMiddle47 M hs a ge cases.1.le reach e c ei onto entry v bad earlier
    cases.2.1 cases.2.2
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem nineFrom47 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 47≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 9 47 40 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongNine D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.eight D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

/- Odd-cycle closing with two separately priced return branches.
The intermediate rank-eight word is retained for the four-set price. -/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance68 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem tenMiddle68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=68 ∧ 26≤v.length ∧ v.length≤30) ∨
      (Fintype.card Q=67 ∧ 28≤v.length ∧ v.length≤29)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4488 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 67≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<10+3*l ∧ n<10+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+8)+1+2*(j+1)+(d+1)≤C ∧ n-(m+9)+1+2*(j+1)+(n-9+1+1+(d+1))≤C ∧
      6*(d+2+A)+13*(A+n-6)+28*n+d≤4488+63 ∧
      6*(d+2+(n+d-6))+13*C+28*n+d≤4488+63:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,lo,hi⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨9,20,25,74,143,by decide⟩
      · exact ⟨7,20,26,76,139,by decide⟩
      · exact ⟨5,20,27,78,135,by decide⟩
      · exact ⟨3,20,28,80,131,by decide⟩
      · exact ⟨1,20,29,82,127,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,20,27,78,131,by decide⟩
      · exact ⟨2,20,28,80,127,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤9:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 10)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 10))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 9 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤8 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 9 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p9:=start M hs u 9 (by decide) (by omega) ru
  have result (t Y : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤8)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤7) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p7 : PairIn M 7 (t+n-4))
      (budget : 6*Y+13*t+28*n+d≤4488+63) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4488:=by
    obtain ⟨z6,l6,r6⟩:=advance68 M 7 _ p7 z rz
    have p6:=reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
    obtain ⟨z5,l5,r5⟩:=advance68 M 6 _ p6 z6 r6
    have p5:=reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
    obtain ⟨z4,l4,r4⟩:=advance68 M 5 _ p5 z5 r5
    have p4:=reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
    obtain ⟨z3,l3,r3⟩:=advance68 M 4 _ p4 z4 r4
    have p3:=reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
    obtain ⟨z2,l2,r2⟩:=advance68 M 3 _ p3 z3 r3
    have p2:=OddCycle.ten M hs (by omega) [a] ra _ _ _ _ p3 p5 p7 p9
    obtain ⟨w,b,hw⟩:=advance68 M 2 _ p2 z2 r2
    simp only [List.length_singleton] at l5 l4 l3 l2 b
    exact ⟨w,sync_of_one M hw,by omega⟩
  rcases one with fast|held
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
    refine result (A+n-6) (d+2+A) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    have p:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto C held
    refine result C (d+2+(n+d-6)) y z ry rz (by omega) (by omega) ?_ bigB
    intro f fi
    obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
    exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩

end LongReturns.NearWindow

/- Odd-cycle closing with two separately priced return branches.
The intermediate rank-eight word is retained for the four-set price. -/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance69 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem tenMiddle69 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=69 ∧ 28≤v.length ∧ v.length≤30) ∨
      (Fintype.card Q=70 ∧ v.length=31)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 69≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<10+3*l ∧ n<10+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+8)+1+2*(j+1)+(d+1)≤C ∧ n-(m+9)+1+2*(j+1)+(n-9+1+1+(d+1))≤C ∧
      6*(d+2+A)+13*(A+n-6)+28*n+d≤(n-1)^2+63 ∧
      6*(d+2+(n+d-6))+13*C+28*n+d≤(n-1)^2+63:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,hv⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨6,20,27,78,139,by decide⟩
      · exact ⟨4,20,28,80,135,by decide⟩
      · exact ⟨2,20,29,82,131,by decide⟩
    · rw [q,hv]
      exact ⟨1,21,30,85,131,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤9:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 10)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 10))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 9 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤8 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 9 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p9:=start M hs u 9 (by decide) (by omega) ru
  have result (t Y : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤8)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤7) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p7 : PairIn M 7 (t+n-4))
      (budget : 6*Y+13*t+28*n+d≤(n-1)^2+63) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2:=by
    obtain ⟨z6,l6,r6⟩:=advance69 M 7 _ p7 z rz
    have p6:=reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
    obtain ⟨z5,l5,r5⟩:=advance69 M 6 _ p6 z6 r6
    have p5:=reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
    obtain ⟨z4,l4,r4⟩:=advance69 M 5 _ p5 z5 r5
    have p4:=reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
    obtain ⟨z3,l3,r3⟩:=advance69 M 4 _ p4 z4 r4
    have p3:=reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
    obtain ⟨z2,l2,r2⟩:=advance69 M 3 _ p3 z3 r3
    have p2:=OddCycle.ten M hs (by omega) [a] ra _ _ _ _ p3 p5 p7 p9
    obtain ⟨w,b,hw⟩:=advance69 M 2 _ p2 z2 r2
    simp only [List.length_singleton] at l5 l4 l3 l2 b
    exact ⟨w,sync_of_one M hw,by change w.length≤(n-1)^2;omega⟩
  rcases one with fast|held
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
    refine result (A+n-6) (d+2+A) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    have p:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto C held
    refine result C (d+2+(n+d-6)) y z ry rz (by omega) (by omega) ?_ bigB
    intro f fi
    obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
    exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩

end LongReturns.NearWindow

/- A square bound from 68 states, including proper terminal components. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem strongTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 68 (Fintype.card Q) := by
  have floor : (if Fintype.card Q<68 then 4488 else 4489+134*(Fintype.card Q-68))≤cap 68 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 68 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 10 (by decide) rank
  by_cases late : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.tenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 68 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  by_cases smallN : Fintype.card Q≤68
  · have ranges : (Fintype.card Q=68 ∧ 26≤v.length ∧ v.length≤30) ∨
        (Fintype.card Q=67 ∧ 28≤v.length ∧ v.length≤29) := by split at floor <;> omega
    obtain ⟨z,hz,zl⟩:=NearWindow.tenMiddle68 M hs a reach e c ei onto entry v bad earlier ranges
    exact ⟨z,hz,by split at floor <;> omega⟩
  have ranges : (Fintype.card Q=69 ∧ 28≤v.length ∧ v.length≤30) ∨
      (Fintype.card Q=70 ∧ v.length=31) := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=NearWindow.tenMiddle69 M hs a reach e c ei onto entry v bad earlier ranges
  exact ⟨z,hz,by rw [cap,if_neg (by omega)];exact zl⟩

theorem tenFrom68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 68≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 10 68 60 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongTen D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.nine D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Window54

/- A transitive permutation action on the eleven labels provides a direct
pair price. Both the actual prefix and the last pair use the same radii. -/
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

/- Eleven labels with a short one- or two-orbit window. The affine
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

end LongReturns.SplitEleven

/- An intermediate first singular return at rank eleven. A single
cheap orbit gives a prime-degree bound, two orbits give an affine bound. -/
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

/- A square bound from 96 states, including proper terminal components. -/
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

/-
# A seven-set price for an invariant part of the collapsing pair

We extend the common-core argument to the boundary with only one
missing point. If the complement itself is hard, count the cross edges
obtained by pulling back along cheap returns. Three layers suffice.
-/
namespace LongReturns.CrossTen
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth SplitWindow ChromaticFive

theorem avoidProper {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : ¬ Uᶜ ⊆ X)
    (m : ℕ) (diff : X.card<D.card+m) :
    ∃ w : List γ,w.length≤ m ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) := by
  classical
  by_contra! all
  let Y (j : ℕ) := univ.filter (fun i => ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D)
  have mem (j : ℕ) (i : I) : i∈Y j ↔ ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D := by
    simp [Y]
  have inside (j : ℕ) : D⊆Y j := fun i hi => (mem _ _).mpr ⟨[],by simp,hi⟩
  have cover (j : ℕ) (hj : j≤ m) : Y j⊆X := by
    intro i hi
    obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all w (wl.trans hj) hit)
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A perm w
    change A.evalFrom x w=A.evalFrom i w at eq
    rw [hp,hp] at eq
    exact p.injective eq ▸ hx
  have stay (w : List γ) (i : I) (hi : i∈U) : A.evalFrom i w∈U := by
    induction w generalizing i with
    | nil => exact hi
    | cons b w ih => exact ih _ (st _ hi b)
  obtain ⟨u,hu⟩ := pos
  obtain ⟨d,hd⟩ := start
  have step (j : ℕ) (hj : j< m) : Y j⊂Y (j+1) := by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
      exact (mem _ _).mpr ⟨w,by omega,hit⟩
    intro back
    have keep : Closed A (Y j)ᶜ := by
      intro i hi b
      apply mem_compl.mpr
      intro h
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp h
      exact mem_compl.mp hi (back ((mem _ _).mpr ⟨b::w,by simp;omega,hit⟩))
    have yes : u∈(Y j)ᶜ := by
      apply mem_compl.mpr
      intro contra
      obtain ⟨w,_,hit⟩ := (mem _ _).mp contra
      exact mem_compl.mp (sub hit) (stay w u hu)
    have proper : (Y j)ᶜ≠univ := by
      intro eq
      exact mem_compl.mp (show d∈(Y j)ᶜ from eq ▸ mem_univ d) (inside j hd)
    rcases only _ ⟨u,yes⟩ proper keep with eq|eq
    · have eq' : Y j=Uᶜ := by rw [←eq,compl_compl]
      exact room (by rw [←eq'];exact cover j hj.le)
    · rw [eq] at yes
      exact mem_compl.mp yes hu
  have grow (j : ℕ) (hj : j≤ m) : D.card+j≤(Y j).card := by
    induction j with
    | zero => simpa only [Nat.add_zero] using card_le_card (inside 0)
    | succ j ih =>
      have small := ih (by omega)
      have large := card_lt_card (step j (by omega))
      omega
  exact (not_le.mpr diff) ((grow m le_rfl).trans (card_le_card (cover m le_rfl)))


variable {α Q : Type}
theorem riseEight (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (j : ℕ) (more : r<2*j) (size : j+2≤r)
    (B : ℕ) (posB : 0<B) (prev : Turn M e (j+1) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y})
    (edge : U.card=2 → ∃ i∈Uᶜ,∃ q∈Uᶜ,i≠q ∧ Cheap M (B-1) (e i) (e q)) :
    Turn M e j (B+(r-j+1)*(l+1)) := by
  classical
  let R (u v : Fin r) := ∃ (t : List α) (g : Fin r→Fin r),t.length≤B ∧
    (∀ i,M.evalFrom (e i) t=e (g i)) ∧ g u=g v
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤j := by
    by_contra! fail
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show j+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,t,ht,ne,eq⟩ := prev Y sz
    exact ind _ (sub hi) _ (sub ht) ne ⟨w,f,wl,act,eq⟩
  let A := action M e c l
  have inj (b : Letter α l) : Function.Injective (fun i => A.step i b) := perm b.val b.property
  intro X xc
  obtain ⟨w,wl,move⟩ : ∃ w : List (Letter α l),w.length≤r-j+1 ∧
      ¬Independent R (X.image (fun i => A.evalFrom i w)) := by
    by_cases ind : Independent R X
    swap
    · exact ⟨[],by simp,by simpa using ind⟩
    obtain ⟨D,out,ds,common⟩ := outside R x y xy ⟨h,s,hl,gate,hit⟩ j cap X xc ind
    rw [Fintype.card_fin] at ds
    have small := (card_le_card sub).trans (card_pair xy).le
    have room : ¬ Uᶜ ⊆ X := by
      intro wide
      have big:=card_le_card wide
      rw [card_compl,Fintype.card_fin] at big
      obtain ⟨i,hi,q,hq,ne,w,wl,eq⟩:=edge (by omega)
      apply ind _ (wide hi) _ (wide hq) ne
      refine ⟨w++[a],fun u => c (M.evalFrom (e u) w),by simp;omega,?_,congrArg c eq⟩
      intro u;rw [DFA.evalFrom_of_append];exact entry _
    obtain ⟨w,wl,avoid⟩ := avoidProper A inj U pos st only D X
      (fun i hi => mem_compl.mpr (fun ii => mem_compl.mp (out hi) (sub ii)))
      (card_pos.mp (by omega)) room (r-j+1) (by omega)
    refine ⟨w,wl,fun ind => avoid (common _ ?_ ind)⟩
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A inj w
    simp only [hp,card_image_of_injective _ p.injective,xc]
  have costBound (w : List (Letter α l)) : cost fee w≤w.length*(l+1) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have cheap : fee b≤l+1 := Nat.add_le_add_right b.property 1
      simp only [cost_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨z,zl,act⟩ := realize M a e c entry l w
  have bound := zl.trans ((costBound w).trans (Nat.mul_le_mul_right (l+1) wl))
  unfold Independent at move
  push Not at move
  obtain ⟨u,hu,v,hv,ne,t,g,tl,ag,eq⟩ := move
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  refine ⟨z++t,fun i => g (A.evalFrom i w),by rw [List.length_append];omega,?_,
    i,hi,q,hq,fun h => ne (h ▸ rfl),eq⟩
  intro i
  rw [DFA.evalFrom_of_append,act,ag]


abbrev J := Fin 10
variable [Fintype Q]

/-- With two labels in U, each endpoint must have an edge to its complement
if that complement has no internal edge at the one-missing price. -/
theorem seeds (M : DFA α Q) (e : J → Q) (B : ℕ) (prev : Turn M e 9 B)
    (U : Finset J) (sz : U.card=2)
    (hard : ∀ i∈Uᶜ,∀ k∈Uᶜ,i≠k → ¬Cheap M B (e i) (e k))
    (p : J) (pu : p∈U) : ∃ i∈Uᶜ,Cheap M B (e p) (e i) := by
  have sz' : (insert p Uᶜ).card=9 := by
    rw [card_insert_of_notMem (by simpa using pu),card_compl,sz]
    decide
  obtain ⟨z,g,zl,eff,i,hi,k,hk,ne,eq⟩:=prev _ sz'
  have edge : Cheap M B (e i) (e k) := ⟨z,zl,by rw [eff,eff,eq]⟩
  rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hk with rfl|hk₁
  · exact (ne rfl).elim
  · exact ⟨_,hk₁,edge⟩
  · exact ⟨_,hi₁,edge.symm⟩
  · exact (hard _ hi₁ _ hk₁ ne edge).elim

/- Count ordered cross edges. If one level stops growing, the complement
of its projection is closed. The two-orbit condition forces all eight
outside vertices to be incident. Otherwise three levels give five edges. -/
set_option maxHeartbeats 1200000 in
theorem crossFive (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q)) (j : ℕ)
    (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (U : Finset J) (sz : U.card=2) (st : Closed (action M e c j) U)
    (only : ∀ T : Finset J,T.Nonempty → T≠univ → Closed (action M e c j) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (seed : ∀ p∈U,∃ i∈Uᶜ,Cheap M B (e p) (e i)) :
    ∃ p∈U,∃ T : Finset J,T⊆Uᶜ ∧ 3≤T.card ∧ ∀ i∈T,Cheap M (B+3*(j+1)) (e p) (e i) := by
  classical
  let A:=action M e c j
  let G (d : ℕ) := (U ×ˢ Uᶜ).filter (fun z => Cheap M (B+d*(j+1)) (e z.1) (e z.2))
  have mem (d : ℕ) (i t : J) : (i,t)∈G d ↔
      (i∈U ∧ t∈Uᶜ) ∧ Cheap M (B+d*(j+1)) (e i) (e t) := by simp only [G,mem_filter,mem_product]
  have pos : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=pos
  have proj : U ⊆ (G 0).image Prod.fst := by
    intro p hp
    obtain ⟨i,hi,h⟩:=seed p hp
    exact mem_image.mpr ⟨(p,i),(mem _ _ _).mpr ⟨⟨hp,hi⟩,by simpa using h⟩,rfl⟩
  have first : 2≤(G 0).card := by
    have := (card_le_card proj).trans card_image_le
    omega
  have step (d : ℕ) (low : (G d).card<5) : (G d).card < (G (d+1)).card := by
    have sub : G d ⊆ G (d+1) := by
      rintro ⟨i,t⟩ h
      obtain ⟨m,h⟩:=(mem _ _ _).mp h
      exact (mem _ _ _).mpr ⟨m,inc h (by rw [Nat.add_mul];omega)⟩
    by_contra! le
    have back := eq_of_subset_of_card_le sub le
    let Y:=(G d).image Prod.snd
    have ys : Y⊆Uᶜ := by
      rintro t ht
      obtain ⟨⟨i,z⟩,iz,rfl⟩:=mem_image.mp ht
      exact ((mem _ _ _).mp iz).1.2
    have closed : Closed A Yᶜ := by
      intro t ht b
      apply mem_compl.mpr
      intro hy
      obtain ⟨⟨p,z⟩,hz,ez⟩:=mem_image.mp hy
      change z=A.step t b at ez
      subst z
      obtain ⟨⟨hp,out⟩,w,wl,hw⟩:=(mem _ _ _).mp hz
      have tu : t∈Uᶜ := mem_compl.mpr (fun h => mem_compl.mp out (st t h b))
      have stepU : U.image (fun r => A.step r b) = U := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun r hr=>st r hr b))
        have inj : Function.Injective (fun i => A.step i b) := perm b.val b.property
        exact (card_image_of_injective U inj).ge
      obtain ⟨i,hi,ip⟩:=mem_image.mp (show p∈U.image (fun r => A.step r b) by rw [stepU];exact hp)
      have act (q : J) : M.evalFrom (e q) (b.val++[a])=e (A.step q b) := by
        rw [DFA.evalFrom_of_append]; exact entry _
      apply mem_compl.mp ht
      refine mem_image.mpr ⟨(i,t),?_,rfl⟩
      rw [back]
      refine (mem _ _ _).mpr ⟨⟨hi,tu⟩,(b.val++[a])++w,?_,?_⟩
      · simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
        have := b.property
        omega
      · rw [DFA.evalFrom_of_append,act,ip,DFA.evalFrom_of_append,act];exact hw
    obtain ⟨i,hi,ip⟩:=seed x hx
    have iy : i∈Y := mem_image.mpr ⟨(x,i),(mem _ _ _).mpr ⟨⟨hx,hi⟩,inc ip (by omega)⟩,rfl⟩
    have xy : x∈Yᶜ:=mem_compl.mpr (fun h => mem_compl.mp (ys h) hx)
    have yprop : Yᶜ≠univ := by intro eq;exact mem_compl.mp (show i∈Yᶜ from eq ▸ mem_univ _) iy
    rcases only _ ⟨x,xy⟩ yprop closed with eq|eq
    · have b : Y.card≤(G d).card:=card_image_le
      have large : Y.card=8:=by rw [←compl_compl Y,eq,card_compl,sz];decide
      omega
    · rw [eq] at xy;exact mem_compl.mp xy hx
  have count (d : ℕ) (h : d≤3) : d+2≤(G d).card := by
    induction d with
    | zero => exact first
    | succ d ih =>
      have h₁:=ih (by omega)
      have h₂:=step d
      by_cases small : (G d).card<5
      · have := h₂ small; omega
      have keep : G d ⊆ G (d+1) := by
        rintro ⟨i,t⟩ h
        obtain ⟨m,h⟩:=(mem _ _ _).mp h
        exact (mem _ _ _).mpr ⟨m,inc h (by rw [Nat.add_mul];omega)⟩
      have := card_le_card keep
      omega
  let T (p : J):=Uᶜ.filter (fun i=>Cheap M (B+3*(j+1)) (e p) (e i))
  by_contra! no
  have small (p : J) (hp : p∈U) : (T p).card≤2 := by
    by_contra! fail
    obtain ⟨i,hi,bad⟩:=no p hp (T p) (filter_subset _ _) (by omega)
    exact bad (mem_filter.mp hi).2
  have sub : G 3 ⊆ U.biUnion (fun p => (T p).image (fun i => (p,i))) := by
    rintro ⟨p,i⟩ h
    obtain ⟨⟨hp,hi⟩,edge⟩:=(mem _ _ _).mp h
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,edge⟩,rfl⟩⟩
  have total : (G 3).card≤4 := calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p ∈ U, 2 := sum_le_sum (fun p hp => card_image_le.trans (small p hp))
    _ = 4 := by simp [sz]
  have := count 3 le_rfl
  omega



/-- A label with four cheap neighbours must be absent from any
seven-set whose pairs are all expensive. -/
theorem anchorPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (B : ℕ) (p : J) (T : Finset J) (sz : 4≤T.card) (out : p∉T)
    (edges : ∀ i∈T,Cheap M B (e p) (e i)) : PairIn M 7 (B+Fintype.card Q) := by
  classical
  intro z _
  obtain ⟨q,hq⟩:=onto p
  let test (y : Q) : ℚ := if c y=p then 1 else 0
  obtain ⟨w,wl,bad⟩:=breakAt 7 (by decide) M hs test z reach q (by simp [test,hq])
  let g (i : Fin 7):= c (M.evalFrom (z i) w)
  have pos : 0<Fintype.card Q:=Fintype.card_pos_iff.mpr ⟨q⟩
  by_contra fail
  have hard (i k : Fin 7) (ne : i≠k) : ¬Cheap M B (e (g i)) (e (g k)) := by
    rintro ⟨v,vl,eff⟩
    apply fail
    exact ⟨i,k,ne,w++a::v,by simp;omega,
      by simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,g] using eff⟩
  have inj : Function.Injective g:=by
    intro i k eq
    by_contra ne
    exact hard i k ne (by rw [eq];exact Cheap.refl _ _ _)
  have avoid (i : Fin 7) : g i≠p := by
    intro eq
    have sub : univ.image g ⊆ Tᶜ:=by
      intro y hy
      obtain ⟨k,_,rfl⟩:=mem_image.mp hy
      apply mem_compl.mpr
      intro hit
      have ne : i≠k:=by intro h;subst k;rw [eq] at hit;exact out hit
      exact hard i k ne (by rw [eq];exact edges _ hit)
    have b:=card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,card_compl,Fintype.card_fin] at b
    change 7≤10-T.card at b
    omega
  apply bad
  exact sum_eq_zero (fun i _ => if_neg (avoid i))

set_option maxHeartbeats 1600000 in
theorem priceSeven (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (j : ℕ)
    (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (U : Finset J) (pos : U.Nonempty) (st : Closed (action M e c j) U)
    (only : ∀ T : Finset J,T.Nonempty → T≠univ → Closed (action M e c j) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (prev : Turn M e 9 B)
    (h : List α) (hl : h.length≤B) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : J) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    PairIn M 7 (B+3*(j+1)+Fintype.card Q) := by
  classical
  by_cases easy : U.card=2 → ∃ i∈Uᶜ,∃ q∈Uᶜ,i≠q ∧ Cheap M B (e i) (e q)
  · have step:=riseEight M a 10 e c entry j perm U pos st only 8 (by decide) (by decide)
      (B+1) (by omega) (NearWindow.loosen prev (by omega)) h (by omega) s gate x y xy hit sub
      (by simpa using easy)
    have price:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto _ step
    have size : 10≤Fintype.card Q:=by simpa [J] using Fintype.card_le_of_surjective c onto
    apply SplitWindow.relax price
    simp only [List.length_singleton]
    omega
  push Not at easy
  obtain ⟨sz,hard⟩:=easy
  obtain ⟨p,hp,T,ts,tc,hT⟩:=crossFive M a e c entry j perm U sz st only B (seeds M e B prev U sz hard)
  have uf : U=({x,y}:Finset J):=eq_of_subset_of_card_le sub (by rw [sz,card_pair xy])
  have other : ∃ q∈U,q≠p ∧ s p=s q:=by
    rw [uf] at hp ⊢
    rcases mem_insert.mp hp with rfl|hy
    · exact ⟨y,by simp,Ne.symm xy,hit⟩
    · obtain rfl:=mem_singleton.mp hy
      exact ⟨x,by simp,xy,hit.symm⟩
  obtain ⟨q,hq,ne,eq⟩:=other
  have out (i : J) (hi : i∈U) : i∉T:=fun ti=>mem_compl.mp (ts ti) hi
  apply anchorPrice M hs reach a e c onto entry _ p (insert q T)
  · rw [card_insert_of_notMem (out q hq)];omega
  · simp [Ne.symm ne,out p hp]
  intro i hi
  rcases mem_insert.mp hi with rfl|hT'
  · exact ⟨h,by omega,by rw [gate,gate,eq]⟩
  · exact hT _ hT'



end LongReturns.CrossTen

/- The rank-ten letter threshold at 67, including proper terminal components.
We retain the seven-set price independently of the eight-to-seven step. -/
namespace LongReturns.CrossTen
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse NearWindow Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1400000 in
theorem turnsTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ q t : Q,∃ w : List α,M.evalFrom q w=t)
    (big : 7≤10) (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (j l m A C : ℕ) (jm : j ≤ m) (lm : l ≤ m) (before : m<v.length)
    (third : Fintype.card Q<10+3*l) (room : Fintype.card Q<10+2*m+j)
    (first : m+1+(l+1)+(v.length+1)≤A) (cheap : 2*(j+1)+(v.length+1)≤A)
    (solo : Fintype.card Q-(m+(10-2))+1+2*(j+1)+(v.length+1)≤C)
    (both : Fintype.card Q-(m+(10-1))+1+2*(j+1)+
      (Fintype.card Q-(10-1)+1+1+(v.length+1))≤C) :
    Turn M e (10-1) A ∨ (Turn M e (10-2) C ∧
      PairIn M 7 ((Fintype.card Q-9+1+1+(v.length+1))+3*(j+1)+Fintype.card Q)) := by
  classical
  have perm (u : List α) (ul : u.length ≤ m) :=earlier u (by omega)
  by_cases miss : Trans M e c m
  · have two:=thirds M reach e c l m lm (by simpa using third) (fun u hu=>perm u (by omega))
    have turn:=(turns M a e c entry (by simp) l m lm perm miss two v bad).1
    rw [Fintype.card_fin] at turn
    exact Or.inl (loosen turn first)
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have coll : ∃ x y : (Fin 10),x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset (Fin 10):={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans jm)
  by_cases out : ∀ i : (Fin 10),∃ w : List (Letter α j),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset (Fin 10)) (hc : H.card=Fintype.card (Fin 10)-(10-1)) :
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
    have step:=fromAvoid M e D fee ip (realize M a e c entry j) h s gate x y ne hit (10-1) (2*(j+1)) avoid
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
    refine ⟨twoMissing big M a reach e c ei entry j m (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ back C (by omega) (by omega),?_⟩
    have q := priceSeven M hs reach a e c onto entry j (fun u ul => perm u (by omega))
      U un su only _ back h (by omega) s gate x y ne hit uf
    rw [hl] at q
    exact q

private theorem advance67 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem tenMiddle67 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=65 ∧ 27≤v.length ∧ v.length≤28) ∨
      (Fintype.card Q=66 ∧ 25≤v.length ∧ v.length≤29) ∨
      (Fintype.card Q=67 ∧ 23≤v.length ∧ v.length≤29)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 65≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<10+3*l ∧ n<10+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+8)+1+2*(j+1)+(d+1)≤C ∧ n-(m+9)+1+2*(j+1)+(n-9+1+1+(d+1))≤C ∧
      6*(d+2+A)+3*(A+n-6)+10*((A+n-6)+n-4)+18*n+d≤4355+23 ∧
      6*(d+2+(n+d-6))+3*C+10*((n+d-6)+3*(j+1)+n)+18*n+d≤4355+23:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,lo,hi⟩|⟨q,lo,hi⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,19,26,75,127,by decide⟩
      · exact ⟨2,19,27,77,123,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨9,19,24,71,139,by decide⟩
      · exact ⟨7,19,25,73,135,by decide⟩
      · exact ⟨5,19,26,75,131,by decide⟩
      · exact ⟨3,19,27,77,127,by decide⟩
      · exact ⟨1,19,28,79,123,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨14,20,22,68,151,by decide⟩
      · exact ⟨12,20,23,70,147,by decide⟩
      · exact ⟨10,20,24,72,143,by decide⟩
      · exact ⟨8,20,25,74,139,by decide⟩
      · exact ⟨6,20,26,76,135,by decide⟩
      · exact ⟨4,20,27,78,131,by decide⟩
      · exact ⟨2,20,28,80,127,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=turnsTen M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤9:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 10)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 10))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 9 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤8 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 9 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p9:=start M hs u 9 (by decide) (by omega) ru
  have result (t Y P : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤8)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤7) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p7 : PairIn M 7 P)
      (budget : 6*Y+3*t+10*P+18*n+d≤4355+23) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355:=by
    obtain ⟨z6,l6,r6⟩:=advance67 M 7 _ p7 z rz
    have p6:=reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
    obtain ⟨z5,l5,r5⟩:=advance67 M 6 _ p6 z6 r6
    have p5:=reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
    obtain ⟨z4,l4,r4⟩:=advance67 M 5 _ p5 z5 r5
    have p4:=reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
    obtain ⟨z3,l3,r3⟩:=advance67 M 4 _ p4 z4 r4
    have p3:=reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
    obtain ⟨z2,l2,r2⟩:=advance67 M 3 _ p3 z3 r3
    have p2:=OddCycle.ten M hs (by omega) [a] ra _ _ _ _ p3 p5 p7 p9
    obtain ⟨w,b,hw⟩:=advance67 M 2 _ p2 z2 r2
    simp only [List.length_singleton] at l5 l4 l3 l2 b
    exact ⟨w,sync_of_one M hw,by omega⟩
  rcases one with fast|⟨held,price⟩
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
    refine result (A+n-6) (d+2+A) ((A+n-6)+n-4) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    exact result C (d+2+(n+d-6)) ((n+d-6)+3*(j+1)+n) y z ry rz
      (by omega) (by omega) (SplitWindow.relax price (by omega)) bigB

theorem strongBelow68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q)
    (le : Fintype.card Q≤67) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 10 (by decide) rank
  by_cases late : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.tenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤4355
  · exact ⟨w,hw,cheap⟩
  exact tenMiddle67 M hs a reach e c ei onto entry v bad earlier (by omega)

theorem tenFrom67 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 67≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases big : 68≤Fintype.card Q
  · exact tenFrom68 M hs a rank big
  have n : Fintype.card Q=67:=by omega
  rw [n]
  refine RankSplice.assemble M hs a 10 67 n rank
    (fun i=>if i≤67 then 4355 else cap 68 i) (fun i=>60*i) 4356 ?_ ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h r reach lower
    split
    · exact strongBelow68 D h a r reach lower (by assumption)
    · exact strongTen D h a r reach lower
  · intro I _ _ D h k m
    obtain ⟨w,hw,wl⟩:=OddPrices.nine D h m [a] k
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo
    rw [if_pos (by omega)]
  · intro i lt lo
    omega

end LongReturns.CrossTen

open LongReturns.Window54

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro α Q inst dec M hs a
  dsimp only
  intro pay
  by_cases small : Fintype.card Q=34 ∧ (Finset.univ.image (fun q => M.step q a)).card≤8
  · simp only [if_pos small]
    exact at34 M hs a small.2 small.1
  simp only [if_neg small]
  rcases pay with ⟨r,n⟩ | ⟨r,n⟩ | ⟨r,n⟩ | ⟨r,n⟩ | ⟨r,n⟩
  · exact sevenFrom20 M hs a r n
  · exact eightFrom31 M hs a r n
  · exact nineFrom47 M hs a r n
  · exact LongReturns.CrossTen.tenFrom67 M hs a r n
  · exact elevenFrom96 M hs a r n
