import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Compressing a five-point image via a hard-pair pentagon

The two entrances can be independent words. The graph dichotomy, the center of a subset in the pentagon and the
three-pool motion estimate use the original transition table. The
positive-translate and short ball arguments are adapted from the
rank-five reduction R1.H1.R1.H2.R3 and the shortest-exit argument
from @neiam00. The coloring estimates use cerny-proof-notes, section 50.
-/
namespace FiveWindow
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

namespace ChromaticFivePalette
open Finset

abbrev I := Fin 5
def mate (a b i j : I) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (a b i j : I) : Decidable (mate a b i j) := by unfold mate;infer_instance
def one (a b i : I) := if i=b then a else i
def two (a b c d i : I) := if i=b then a else if i=d then c else i

theorem one_ok (a b : I) (h : a≠b) :
    (univ.image (one a b)).card=4 ∧
    ∀ i j,one a b i=one a b j → i=j ∨ mate a b i j := by
  revert a b;decide

theorem two_ok (a b c d : I) (ab : a≠b) (ad : a≠d)
    (cb : c≠b) (cd : c≠d) (bd : b≠d) :
    (univ.image (two a b c d)).card=3 ∧
    ∀ i j,two a b c d i=two a b c d j →
      i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  revert a b c d
  set_option maxRecDepth 100000 in decide

end ChromaticFivePalette


/- Three successive physical compression budgets induced by one five-point word. -/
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

theorem step [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 5 → Q) (v : List α) (c : Q → Fin 5) (onto : Function.Surjective c)
    (entry : ∀ q,M.evalFrom q v=e (c q)) (k : ℕ) (hk : 2 ≤ k)
    (col : Fin 5 → Fin k) (sur : Function.Surjective col) (B : ℕ)
    (merge : ∀ i j,col i=col j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  intro s _
  obtain ⟨u,ul,bad⟩ := short_fiber_collision M hs (col ∘ c) (sur.comp onto) s (by simpa)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := merge _ _ eq
  refine ⟨i,j,diff,u++v++z,by simp only [List.length_append];simp at ul;omega,?_⟩
  simpa only [DFA.evalFrom_of_append,entry] using hit

private theorem pack (M : DFA α Q) (e : Fin 5 → Q) (p : Fin 5 → Fin 5) (k B : ℕ)
    (size : (univ.image p).card=k)
    (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    ∃ c : Fin 5 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let P := univ.image p
  let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
  let pick (i : Fin 5) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
  intro y
  obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
  have eq : pick i=ix.symm y := Subtype.ext hi
  exact ⟨i,by simp [eq]⟩

private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 5 → Q} {a b i j : Fin 5}
    (edge : Cheap M B (e a) (e b)) (matchEdge : ChromaticFivePalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

theorem colorFour (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ c : Fin 5 → Fin 4,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  obtain ⟨a,b,ab,edge⟩ := hit e ei
  obtain ⟨card,classes⟩ := ChromaticFivePalette.one_ok a b ab
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|pair
  · exact Cheap.refl _ _ _
  · exact flip edge pair

private theorem twoColors (M : DFA α Q) (e : Fin 5 → Q) (B : ℕ) (a b c d : Fin 5)
    (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
    (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
    (together : a=c → Cheap M B (e b) (e d)) :
    ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨card,classes⟩ := ChromaticFivePalette.two_ok a b c d ab ad cb cd bd
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|p|p|⟨same,p⟩
  · exact Cheap.refl _ _ _
  · exact flip first p
  · exact flip second p
  · exact flip (together same) p

theorem colorThree (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 4 B) :
    ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  have away (x : Fin 5) : ∃ a b : Fin 5,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
    obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
      Fin.succAbove_ne x j,edge⟩
  obtain ⟨a,b,ab,_,_,first⟩ := away 0
  obtain ⟨c,d,cd,ca,da,second⟩ := away a
  by_cases sep : c≠b ∧ d≠b
  · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
  have join (a b c d : Fin 5) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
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


/- Combine arbitrary four- and five-point entrances, reusing the shorter
one when only three colors are needed.  Both words refer to the original
table.  There is no prefix or factorization relation between them. -/
namespace MixedFiveFour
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

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 5≤Fintype.card Q)
    (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
    (z : List α) (hz : (univ.image (fun q => M.evalFrom q z)).card ≤ 4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5*z.length+2*v.length+6*Fintype.card Q-14 := by
  classical
  obtain ⟨f,_,g,ent4⟩ := label M z 4 (by omega) hz
  obtain ⟨e,ei,c,ent5⟩ := label M v 5 hn hv
  have four := ChromaticFourTail.step M hs (k:=4) (by decide) f z g ent4 id 0
    (fun i j eq => by change i=j at eq;subst j;exact Cheap.refl _ _ _)
  obtain ⟨p,_,cp⟩ := colorThree M e ei _ four
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e v c ent5 p _ cp
  obtain ⟨q,cq⟩ := FourPhysical.color M three f
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) f z g ent4 q _ cq
  obtain ⟨u,ul,hu⟩ := drop M 4 _ four _ hz
  obtain ⟨x,xl,hx⟩ := drop M 3 _ three _ hu
  obtain ⟨y,yl,hy⟩ := drop M 2 _ two _ hx
  refine ⟨z++u++x++y,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hy),?_⟩
  simp only [List.length_append]
  omega

end MixedFiveFour

/- A uniform graph and expansion bound after entering five states.
Either the hard pairs are bipartite after one additional return,
or the only obstruction is a pentagon. Its metric is preserved by
the short returns. Each proper nonempty subset has a unique center,
so moving one center implements any required cyclic translate.
The positive-translate proof is adapted from reduction R3. -/
/- A six-label palette derived from physical compression bounds. -/
namespace SixPalette
open Finset

abbrev I := Fin 6
def mate (a b i j : I) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (a b i j : I) : Decidable (mate a b i j) := by unfold mate;infer_instance
def two (a b c d i : I) := if i=b then a else if i=d then c else i

set_option maxHeartbeats 4000000 in
theorem two_ok (a b c d : I) (ab : a≠b) (ad : a≠d)
    (cb : c≠b) (cd : c≠d) (bd : b≠d) :
    (univ.image (two a b c d)).card=4 ∧
    ∀ i j,two a b c d i=two a b c d j →
      i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  revert a b c d
  set_option maxRecDepth 100000 in decide



open ChromaticFive
variable {α Q : Type*}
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

private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 6 → Q} {a b i j : Fin 6}
    (edge : Cheap M B (e a) (e b)) (matchEdge : SixPalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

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

theorem surjFour (M : DFA α Q) (e : Fin 6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  have away (x : Fin 6) : ∃ a b : Fin 6,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
    obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
      Fin.succAbove_ne x j,edge⟩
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

theorem colorFour (M : DFA α Q) (e : Fin 6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ col : Fin 6 → Fin 4,∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨c,_,hc⟩ := surjFour M e ei B hit
  exact ⟨c,hc⟩
end SixPalette

/- Cost of a rank-six letter with independent four-point and five-point entries. -/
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

theorem costs (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    PairIn M 5 (t.length+Fintype.card Q-4) ∧ PairIn M 4 (t.length+b.length+2*Fintype.card Q-7) ∧
    PairIn M 3 (2*t.length+b.length+3*Fintype.card Q-9) := by
  classical
  obtain ⟨e,ei,c,ec⟩ := label M b 6 hn rank
  obtain ⟨f,fi,d,fd⟩ := label M t 5 (by omega) r5
  have five : PairIn M 5 (t.length+Fintype.card Q-4) := by
    convert ChromaticFourTail.step M hs (k:=5) (by decide) f t d fd id 0
      (fun i j h => by change i=j at h;subst j;exact Cheap.refl _ _ _) using 1
    omega
  obtain ⟨p,cp⟩ := SixPalette.colorFour M e ei _ five
  have four : PairIn M 4 (t.length+b.length+2*Fintype.card Q-7) := by
    convert ChromaticFourTail.step M hs (k:=4) (by decide) e b c ec p _ cp using 1
    omega
  obtain ⟨q,_,cq⟩ := ChromaticFive.colorThree M f fi _ four
  refine ⟨five,four,?_⟩
  convert ChromaticFourTail.step M hs (k:=3) (by decide) f t d fd q _ cq using 1
  omega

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

theorem mixed (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+5*t.length+3*b.length+9*Fintype.card Q-26 := by
  obtain ⟨_,four,three⟩ := costs M hs hn b rank t r5
  obtain ⟨w,hw,paid⟩ := finish M hs (by omega) z r4 _ _ four three
  exact ⟨w,hw,by omega⟩

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9*t.length+3*b.length+11*Fintype.card Q-34 := by
  obtain ⟨five,_,_⟩ := costs M hs hn b rank t r5
  obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
  have r4 : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
  obtain ⟨w,hw,paid⟩ := mixed M hs hn b rank t r5 (t++u) r4
  exact ⟨w,hw,by rw [List.length_append] at paid;omega⟩

end SixPrice

namespace Pentagon
open Finset
abbrev I := Fin 5
def adj (i j : I) : Bool := decide (i+1=j ∨ j+1=i)
def radius (x i : I) : Fin 3 := if x=i then 0 else if adj x i then 1 else 2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem shift : ∀ x i j : I,radius (x+j) (i+j) = radius x i := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem metric (p : I→I) (h : ∀ i j,adj i j=true → adj (p i) (p j)=true) :
    ∀ i j,radius (p i) (p j)=radius i j := by
  revert p
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem onto (p : I→I) (h : ∀ i j,radius (p i) (p j)=radius i j) : Function.Surjective p := by
  apply Finite.surjective_of_injective
  intro i j he
  by_contra ne
  have h' := h i j
  rw [he] at h'
  simp [radius,ne] at h'
  split at h' <;> contradiction

def Center (T : Finset I) (x : I) : Prop := ∀ i j,radius x i=radius x j → (i∈T ↔ j∈T)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem findCenter (T : Finset I) (hT : T.Nonempty) (nT : T≠univ) :
    ∃ x,Center T x ∧ ∀ y,Center T y → x=y := by
  let b (i : I) := decide (i∈T)
  have all : ∀ q : I→Bool,(∃ i,q i=true) → (∃ j,q j=false) →
      ∃ x : I,(∀ i j,radius x i=radius x j → q i=q j) ∧
        ∀ y : I,(∀ i j,radius y i=radius y j → q i=q j) → x=y := by decide +kernel
  obtain ⟨i,hi⟩ := hT
  obtain ⟨j,hj⟩ : ∃ j,j∉T := by by_contra! h;exact nT (Finset.eq_univ_of_forall h)
  obtain ⟨x,c,u⟩ := all b ⟨i,by simp [b,hi]⟩ ⟨j,by simp [b,hj]⟩
  exact ⟨x,fun a d eq => by simpa [b] using c a d eq,
    fun y hy => u y (fun a d eq => by simpa [b] using hy a d eq)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rad_sur (x : I) : Function.Surjective (radius x) := by
  revert x
  unfold Function.Surjective
  decide

end Pentagon

namespace Pentagon

def edge (b : Fin 10 → Bool) (i j : I) : Bool :=
  if i=j then true else
  let lo := min i.val j.val
  let hi := max i.val j.val
  b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else if hi=3 then 2 else 3)
     else if lo=1 then (if hi=2 then 4 else if hi=3 then 5 else 6)
     else if lo=2 then (if hi=3 then 7 else 8) else 9)

def cycles : List (I→I) := [![0,1,2,3,4],![0,1,2,4,3],![0,1,3,2,4],![0,1,3,4,2],
  ![0,1,4,2,3],![0,1,4,3,2],![0,2,1,3,4],![0,2,1,4,3],![0,2,3,1,4],![0,2,4,1,3],
  ![0,3,1,2,4],![0,3,2,1,4]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem classify (b : Fin 10→Bool)
    (ok : ∀ i j k : I,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true)
    (no : ¬∃ p : I→Fin 2,∀ i j,p i=p j → edge b i j=true) :
    ∃ f ∈ cycles,∀ i j,edge b (f i) (f j)=(!adj i j) := by
  revert b
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem bij (f : I→I) (h : f∈cycles) : Function.Bijective f := by
  apply Finite.injective_iff_bijective.mp
  simp only [cycles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Function.Injective <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem patch (a b : I) (ab : adj a b=true) :
    ∃ p : I→Fin 2,∀ i j,p i=p j → adj i j=false ∨
      (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  revert a b
  decide +kernel


open ChromaticFive
variable {α Q : Type*}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extract (M : DFA α Q) (e : I→Q) (B P : ℕ)
    (three : PairIn M 3 B) (fail : ¬ ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (B+P) (e i) (e j)) :
    ∃ f : I ≃ I, (∀ i j,adj i j=false → Cheap M B (e (f i)) (e (f j))) ∧
      ∀ i j,adj i j=true → ¬Cheap M (B+P) (e (f i)) (e (f j)) := by
  classical
  let bit (i j : I) := decide (Cheap M B (e i) (e j))
  let b : Fin 10→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 0 4,bit 1 2,bit 1 3,bit 1 4,
    bit 2 3,bit 2 4,bit 3 4]
  have sym (i j : I) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
    ⟨Cheap.symm,Cheap.symm⟩
  have eqv (i j : I) : edge b i j=true ↔ Cheap M B (e i) (e j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (Cheap.refl _ _ _)
            | simpa [edge,b,bit] using sym _ _
  have ok : ∀ i j k : I,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true := by
    intro i j k
    simpa only [eqv] using everyThree M three (e i) (e j) (e k)
  have lift {x y : Q} (h : Cheap M B x y) : Cheap M (B+P) x y := by
    obtain ⟨u,l,r⟩ := h
    exact ⟨u,by omega,r⟩
  obtain ⟨g,hg,h⟩ := classify b ok (by
    rintro ⟨p,cp⟩
    exact fail ⟨p,fun i j eq => lift ((eqv i j).mp (cp i j eq))⟩)
  let f := Equiv.ofBijective g (bij g hg)
  have lo (i j : I) (hij : adj i j=false) : Cheap M B (e (f i)) (e (f j)) :=
    (eqv (g i) (g j)).mp (by rw [h,hij];rfl)
  refine ⟨f,lo,?_⟩
  intro a d ad good
  obtain ⟨p,hp⟩ := patch a d ad
  apply fail
  refine ⟨p ∘ f.symm,?_⟩
  intro i j eq
  change p (f.symm i)=p (f.symm j) at eq
  have hh : Cheap M (B+P) (e (f (f.symm i))) (e (f (f.symm j))) := by
    rcases hp _ _ eq with same|⟨a1,d1⟩|⟨d1,a1⟩
    · exact lift (lo _ _ same)
    · rw [a1,d1];exact good
    · rw [a1,d1];exact good.symm
  simpa using hh

end Pentagon

namespace Pentagon
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (k : ℕ) (n : Fintype.card Q<5+3*k) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (ei : Function.Injective e) (sur : Function.Surjective c)

include n reach ei sur
theorem noFixed (x : I)
    (h : ∀ v : List α,v.length≤k → ∀ i,radius x (c (M.evalFrom (e i) v))=radius x i) : False := by
  classical
  let P (r : Fin 3) := univ.filter (fun i : I => radius x i=r)
  let D (r : Fin 3) := univ.filter (fun q => radius x (c q)=r)
  have grow (r : Fin 3) : (P r).card+k ≤ (D r).card := by
    obtain ⟨i,hi⟩ := rad_sur x r
    have hp : (P r).Nonempty := ⟨i,by simp [P,hi]⟩
    have hd : D r≠univ := by
      obtain ⟨t,ne⟩ := exists_ne r
      obtain ⟨q,hq⟩ := ((rad_sur x).comp sur) t
      change radius x (c q)=t at hq
      intro eq
      have hm : q∈D r := eq ▸ mem_univ _
      exact ne (hq.symm.trans (mem_filter.mp hm).2)
    have b := short_ball M reach ((P r).image e) (D r) (hp.image _) hd k (by
      intro q hq w wl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _, (h _ wl j).trans (mem_filter.mp hj).2⟩)
    rwa [card_image_of_injective _ ei] at b
  have sizeP : ∑ r,(P r).card=5 := by
    simpa [P,I] using sum_card_fiberwise_eq_card_filter univ univ (radius x)
  have sizeD : ∑ r,(D r).card=Fintype.card Q := by
    simpa [D] using sum_card_fiberwise_eq_card_filter univ univ (fun q => radius x (c q))
  have total := sum_le_sum (s:=univ) (fun i _ => grow i)
  rw [sum_add_distrib,sizeP,sizeD] at total
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  omega

set_option maxHeartbeats 1200000 in
theorem motion (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (iso : ∀ v : List α,v.length≤k → ∀ i j,radius (c (M.evalFrom (e i) v))
       (c (M.evalFrom (e j) v))=radius i j) (x y : I) :
    ∃ w : List α,w.length≤4*(k+t.length) ∧ ∃ p : I→I,p x=y ∧
      (∀ i j,radius (p i) (p j)=radius i j) ∧ ∀ i,M.evalFrom (e i) w=e (p i) := by
  classical
  let L := {v : List α // v.length≤k}
  let A : DFA L I := {start := x,step := fun i v => c (M.evalFrom (e i) v.val),accept := Set.univ}
  have go : ∃ w : List L,A.evalFrom x w=y := by
    by_contra bad
    let T := univ.filter (fun i : I => ∃ w : List L,A.evalFrom x w=i)
    have non : T.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩
    have prop : T≠univ := by
      intro eq
      have hy : y∈T := eq ▸ mem_univ _
      exact bad (mem_filter.mp hy).2
    obtain ⟨u,cu,uniq⟩ := findCenter T non prop
    apply noFixed M k n reach e c ei sur u
    intro v vl
    let p (i : I) := c (M.evalFrom (e i) v)
    have st : T.image p ⊆ T := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,w++[⟨v,vl⟩],by rw [DFA.evalFrom_of_append,hw];rfl⟩
    have ps : Function.Surjective p := onto p (iso v vl)
    have pi := Finite.injective_iff_surjective.mpr ps
    have eq := eq_of_subset_of_card_le st (by rw [card_image_of_injective _ pi])
    have stable (i : I) : p i∈T ↔ i∈T := by
      constructor
      · intro h
        rw [←eq] at h
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact pi he ▸ hj
      · exact fun h => st (mem_image_of_mem _ h)
    have fixed : u=p u := by
      apply uniq
      intro i j
      obtain ⟨a,rfl⟩ := ps i
      obtain ⟨b,rfl⟩ := ps j
      rw [stable,stable]
      have is (i j : I) : radius (p i) (p j)=radius i j := iso v vl i j
      rw [is,is]
      exact cu a b
    intro i
    change radius u (p i)=radius u i
    exact (congrArg (fun q => radius q (p i)) fixed).trans (iso v vl u i)
  let D := univ.erase y
  obtain ⟨v,hv⟩ := go
  obtain ⟨w,hw,wl⟩ := short_exit A x D ⟨v,by simp [D,hv]⟩
  have hit : A.evalFrom x w=y := by simpa [D] using hw
  have small : w.length≤4 := by simpa [D,card_erase_of_mem,I] using wl
  have act (u : List L) : ∃ z : List α,z.length≤(k+t.length)*u.length ∧
      (∀ i j,radius (A.evalFrom i u) (A.evalFrom j u)=radius i j) ∧
      ∀ i,M.evalFrom (e i) z=e (A.evalFrom i u) := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ _ => rfl,fun _ => rfl⟩
    | cons b u ih =>
      obtain ⟨z,zl,s,g⟩ := ih
      have bl := b.property
      refine ⟨(b.val++t)++z,by simp only [List.length_append,List.length_cons,Nat.mul_succ];omega,?_,?_⟩
      · exact fun i j => (s (A.step i b) (A.step j b)).trans (iso b.val bl i j)
      · intro i
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,entry,g]
        rfl
  obtain ⟨z,zl,s,g⟩ := act w
  exact ⟨z,zl.trans (by rw [Nat.mul_comm 4];exact Nat.mul_le_mul_left _ small),fun i => A.evalFrom i w,hit,s,g⟩
end Pentagon

namespace Pentagon
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 4000000 in
private theorem positive_translate (s : Fin 5 → Fin 5) (hs : ¬ Function.Injective s)
    (T : Finset (Fin 5)) (hT : 0 < T.card) (ht : T.card < 5) :
    ∃ j : Fin 5, T.card < (Finset.univ.filter fun i => s i + j ∈ T).card := by
  classical
  let wt (i : Fin 5) := (Finset.univ.filter fun x => s x = i).card
  have wsum : ∑ i, wt i = 5 := by
    simpa [wt] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ s
  have notone : ¬ ∀ i, wt i ≤ 1 := by
    intro hall
    apply hs
    intro x y hxy
    apply Finset.card_le_one.mp (hall (s x))
    · simp
    · simp [hxy]
  have weighted (j : Fin 5) :
      (Finset.univ.filter fun i => s i + j ∈ T).card =
        ∑ i : Fin 5, if i+j ∈ T then wt i else 0 := by
    let V := Finset.univ.filter (fun i : Fin 5 => i+j ∈ T)
    have hf : (Finset.univ.filter fun i => s i ∈ V) =
        Finset.univ.filter (fun i => s i+j ∈ T) := by ext; simp [V]
    rw [← hf, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ V s]
    exact Finset.sum_filter _ _
  have size : T.card = ∑ i : Fin 5, if i ∈ T then 1 else 0 := by simp
  by_contra! bad
  have bound (j : Fin 5) := (weighted j).symm.trans_le (bad j)
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have b3 := bound 3
  have b4 := bound 4
  simp only [Fin.sum_univ_five] at wsum size b0 b1 b2 b3 b4
  simp only [show (0 + 0 : Fin 5) = 0 by decide,
    show (0 + 1 : Fin 5) = 1 by decide,
    show (0 + 2 : Fin 5) = 2 by decide,
    show (0 + 3 : Fin 5) = 3 by decide,
    show (0 + 4 : Fin 5) = 4 by decide,
    show (1 + 0 : Fin 5) = 1 by decide,
    show (1 + 1 : Fin 5) = 2 by decide,
    show (1 + 2 : Fin 5) = 3 by decide,
    show (1 + 3 : Fin 5) = 4 by decide,
    show (1 + 4 : Fin 5) = 0 by decide,
    show (2 + 0 : Fin 5) = 2 by decide,
    show (2 + 1 : Fin 5) = 3 by decide,
    show (2 + 2 : Fin 5) = 4 by decide,
    show (2 + 3 : Fin 5) = 0 by decide,
    show (2 + 4 : Fin 5) = 1 by decide,
    show (3 + 0 : Fin 5) = 3 by decide,
    show (3 + 1 : Fin 5) = 4 by decide,
    show (3 + 2 : Fin 5) = 0 by decide,
    show (3 + 3 : Fin 5) = 1 by decide,
    show (3 + 4 : Fin 5) = 2 by decide,
    show (4 + 0 : Fin 5) = 4 by decide,
    show (4 + 1 : Fin 5) = 0 by decide,
    show (4 + 2 : Fin 5) = 1 by decide,
    show (4 + 3 : Fin 5) = 2 by decide,
    show (4 + 4 : Fin 5) = 3 by decide] at b0 b1 b2 b3 b4
  apply notone
  have allwt : wt 0 ≤ 1 ∧ wt 1 ≤ 1 ∧ wt 2 ≤ 1 ∧ wt 3 ≤ 1 ∧ wt 4 ≤ 1 := by
    by_cases t0 : (0 : Fin 5) ∈ T <;> by_cases t1 : (1 : Fin 5) ∈ T <;>
      by_cases t2 : (2 : Fin 5) ∈ T <;> by_cases t3 : (3 : Fin 5) ∈ T <;>
      by_cases t4 : (4 : Fin 5) ∈ T <;>
      simp only [*, if_true, if_false] at size b0 b1 b2 b3 b4 <;> omega
  intro i
  fin_cases i
  · exact allwt.1
  · exact allwt.2.1
  · exact allwt.2.2.1
  · exact allwt.2.2.2.1
  · exact allwt.2.2.2.2


variable {α Q : Type*} (M : DFA α Q) (e : I→Q)

theorem expand (P : ℕ) (motion : ∀ x y : I,∃ w : List α,w.length≤P ∧ ∃ p : I→I,p x=y ∧
    (∀ i j,radius (p i) (p j)=radius i j) ∧ ∀ i,M.evalFrom (e i) w=e (p i))
    (z : List α) (s : I → I) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s) :
    ∃ (w : List α) (x : Q),(∀ i,M.evalFrom (e i) w=x) ∧ w.length≤3*P+4*z.length := by
  classical
  have expandBy (k : ℕ) : ∀ (T : Finset I),0<T.card → 5≤T.card+k →
      ∃ w : List α,w.length≤k*(P+z.length) ∧ ∀ i,∃ j ∈ T,M.evalFrom (e i) w=e j := by
    induction k with
    | zero =>
      intro T ht h
      have eq : T = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
      exact ⟨[], by simp, fun i => ⟨i, by simp [eq], by simp⟩⟩
    | succ k ih =>
      intro T ht h
      by_cases large : 5 ≤ T.card
      · have eq : T = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using large)
        exact ⟨[], by simp, fun i => ⟨i, by simp [eq], by simp⟩⟩
      obtain ⟨j,hj⟩ := positive_translate s hs T ht (by omega)
      let U := univ.filter (fun i => s i + j ∈ T)
      change T.card < U.card at hj
      obtain ⟨w,hw,hm⟩ := ih U (by omega) (by omega)
      obtain ⟨x,cx,_⟩ := findCenter T (card_pos.mp ht) (by intro he;apply large;simp [he,I])
      obtain ⟨r,hr,p,move,iso,eff⟩ := motion (x-j) x
      refine ⟨w ++ z ++ r, ?_, ?_⟩
      · simp only [List.length_append];rw [Nat.succ_mul];omega
      · intro i
        obtain ⟨a,ha,ea⟩ := hm i
        have same := iso (x-j) (s a)
        rw [move] at same
        have rr := shift (x-j) (s a) j
        rw [sub_add_cancel] at rr
        exact ⟨p (s a),(cx _ _ (same.trans rr.symm)).mpr (mem_filter.mp ha).2,by
          rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,ea,hz,eff]⟩
  classical
  obtain ⟨i,j,equal,ne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    by_contra! h
    exact hs (fun _ _ he => h _ _ he)
  let T := Finset.univ.filter (fun x => s x = s i)
  have hsub : ({i,j} : Finset (Fin 5)) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · simp [T,h]
    · simp [T,Finset.mem_singleton.mp h,equal]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair ne] at hcard
  obtain ⟨w, hw, hm⟩ := expandBy 3 T (by omega) (by omega)
  refine ⟨w ++ z, e (s i), ?_, ?_⟩
  · intro q
    obtain ⟨x,hx,eq⟩ := hm q
    rw [DFA.evalFrom_of_append, eq, hz, (Finset.mem_filter.mp hx).2]
  · simp only [List.length_append]; omega


end Pentagon

/- A dichotomy for arbitrary five-point entrances. -/
namespace Pentagon
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing)
variable (n : 5≤Fintype.card Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)

omit [Fintype Q] [DecidableEq Q] in
theorem relax {k B D : ℕ} (h : PairIn M k B) (le : B≤D) : PairIn M k D := by
  intro e ei
  obtain ⟨i,j,ne,u,ul,eq⟩ := h e ei
  exact ⟨i,j,ne,u,ul.trans le,eq⟩

include hs n reach

set_option maxHeartbeats 1200000 in
theorem bound (hn : 6≤Fintype.card Q) (b : List α)
    (r6 : (univ.image (fun q => M.evalFrom q b)).card≤6) (t : List α)
    (rank : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (k : ℕ) (room : Fintype.card Q<5+3*k) (L : ℕ)
    (graph : 9*t.length+3*b.length+10*Fintype.card Q+k≤L+30)
    (cycle : 17*t.length+12*k+4*Fintype.card Q≤L+16) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L := by
  classical
  by_cases low : (univ.image (fun q => M.evalFrom q t)).card≤4
  · obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) t rank t low
    exact ⟨w,hw,by omega⟩
  let S := univ.image (fun q => M.evalFrom q t)
  let J := Fin 5
  have rc : S.card=5 := by dsimp [S];omega
  let ix : S ≃ J := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rc)
  let e (i : J) : Q := (ix.symm i).val
  let c (q : Q) : J := ix ⟨M.evalFrom q t,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q t=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩

  obtain ⟨h5,h4,h3⟩ := SixPrice.costs M hs hn b r6 t rank
  by_cases col : ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (2*t.length+b.length+3*Fintype.card Q-9+(k+t.length)) (e i) (e j)
  · obtain ⟨p,hp⟩ := col
    have h2 : PairIn M 2 (4*t.length+b.length+4*Fintype.card Q+k-10) := relax M
      (ChromaticFourTail.step M hs (k:=2) (by decide) e t c entry p _ hp) (by omega)
    obtain ⟨u,ul,hu⟩ := drop M 5 _ h5 _ rank
    obtain ⟨v,vl,hv⟩ := drop M 4 _ h4 _ hu
    obtain ⟨z,zl,hz⟩ := drop M 3 _ h3 _ hv
    obtain ⟨w,wl,hw⟩ := drop M 2 _ h2 _ hz
    exact ⟨t++u++v++z++w,sync_of_one M (by
      simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
      simp only [List.length_append];omega⟩
  obtain ⟨f,lo,hi⟩ := extract M e _ (k+t.length) h3 col
  let E : I→Q := e ∘ f
  let C : Q→I := f.symm ∘ c
  have ent (q : Q) : M.evalFrom q t=E (C q) := by simp [E,C,entry]
  have sur : Function.Surjective C := f.symm.surjective.comp onto
  have iso (v : List α) (vl : v.length≤k) : ∀ i j,radius (C (M.evalFrom (E i) v))
       (C (M.evalFrom (E j) v))=radius i j := by
    apply metric (fun i => C (M.evalFrom (E i) v))
    intro i j adjij
    by_contra nope
    have own := lo _ _ (Bool.eq_false_iff.mpr nope)
    obtain ⟨z,zl,eq⟩ := own
    apply hi i j adjij
    refine ⟨v++t++z,by simp only [List.length_append];omega,?_⟩
    change M.evalFrom (E i) (v++t++z)=M.evalFrom (E j) (v++t++z)
    simp only [DFA.evalFrom_of_append,ent]
    exact eq
  have move := motion M k room reach E C (ei.comp f.injective) sur t ent iso
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs C sur E (by decide)
  obtain ⟨w,q,all,wl⟩ := expand M E _ move (v++t) _ (fun i => by
    rw [DFA.evalFrom_of_append,ent]) bad
  simp [I] at vl
  exact ⟨t++w,⟨q,fun x => by rw [DFA.evalFrom_of_append,ent,all]⟩,by
    simp only [List.length_append] at wl ⊢;omega⟩

end Pentagon


end FiveWindow

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro α Q inst dec M hs ge b r6 t rank L branch
  rcases branch with fast|⟨reach,k,room,graph,cycle⟩
  · obtain ⟨w,hw,cost⟩ := FiveWindow.SixPrice.reset M hs ge b r6 t rank
    exact ⟨w,hw,by omega⟩
  · exact FiveWindow.Pentagon.bound M hs (by omega) reach ge b r6 t rank k room L graph cycle
