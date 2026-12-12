import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Thirteen states with a six-image letter

All prices count original letters. This proof uses the weighted return,
coloring and physical pool estimates of cerny-proof-notes by @wzcxykcywl233,
sections 50 and 51. The short ball and exit tools come from R1.H1.R1.H2.R3,
including the shortest-exit argument by @neiam00. The scalar constraint
adapts the short fiber collision argument. The new steps include transport
of a five-cycle, a two-point cover obstruction, and direct triple compression
when the cheap group preserves the obstructing pair.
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

/-- If all short returns preserve both sides of a nontrivial cut of the
image, their disjoint fiber pools require at least |A|+|B|+2k states. -/
theorem short_return_cut {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w = y)
    (a : α) (A B : Finset Q) (hA : A.Nonempty) (hB : B.Nonempty) (dis : Disjoint A B)
    (k : ℕ) (left : ∀ x ∈ A, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ A)
    (right : ∀ x ∈ B, ∀ w : List α, w.length ≤ k → M.step (M.evalFrom x w) a ∈ B) :
    A.card+B.card+2*k ≤ Fintype.card Q := by
  classical
  let U := Finset.univ.filter (fun x => M.step x a ∈ A)
  let V := Finset.univ.filter (fun x => M.step x a ∈ B)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  have hu : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hx [] (by simp)⟩
  have hv : y ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hy [] (by simp)⟩
  have uProper : U ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV (eq ▸ Finset.mem_univ y) hv
  have vProper : V ≠ Finset.univ := fun eq => Finset.disjoint_left.mp hUV hu (eq ▸ Finset.mem_univ x)
  have l := short_ball M reach A U ⟨x,hx⟩ uProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, left _ hq w hw⟩)
  have r := short_ball M reach B V ⟨y,hy⟩ vProper k (fun q hq w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, right _ hq w hw⟩)
  have total : U.card + V.card ≤ Fintype.card Q := by
    rw [← Finset.card_union_of_disjoint hUV]
    exact Finset.card_le_univ _
  omega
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

namespace CliqueCert
open Finset Matrix
abbrev V := Fin 6
abbrev E := Fin 15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def left : E → V := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def right : E → V := ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def edgeKey (x y : V) : E := (![![0,0,1,2,3,4],![0,0,5,6,7,8],![1,5,0,9,10,11],![2,6,9,0,12,13],![3,7,10,12,0,14],![4,8,11,13,14,0]]) x y
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def groups : Fin 21 → Finset E := ![{0,1,2,5,6,9},{0,1,3,5,7,10},{0,1,4,5,8,11},{0,2,3,6,7,12},{0,2,4,6,8,13},{0,3,4,7,8,14},{1,2,3,9,10,12},{1,2,4,9,11,13},{1,3,4,10,11,14},{2,3,4,12,13,14},{5,6,7,9,10,12},{5,6,8,9,11,13},{5,7,8,10,11,14},{6,7,8,12,13,14},{9,10,11,12,13,14},{0,1,2,3,4},{0,5,6,7,8},{1,5,9,10,11},{2,6,9,12,13},{3,7,10,12,14},{4,8,11,13,14}]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def testFour : Fin 15 → Finset V := ![{0,1,2,3},{0,1,2,4},{0,1,2,5},{0,1,3,4},{0,1,3,5},{0,1,4,5},{0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{1,2,3,4},{1,2,3,5},{1,2,4,5},{1,3,4,5},{2,3,4,5}]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def classes : Fin 90 → V → Fin 3 := ![![2,2,2,2,1,0],![2,2,2,1,2,0],![2,2,2,1,1,0],![2,2,2,1,0,2],![2,2,2,1,0,1],![2,2,2,1,0,0],![2,2,1,2,2,0],![2,2,1,2,1,0],![2,2,1,2,0,2],![2,2,1,2,0,1],![2,2,1,2,0,0],![2,2,1,1,2,0],![2,2,1,1,1,0],![2,2,1,1,0,2],![2,2,1,1,0,1],![2,2,1,1,0,0],![2,2,1,0,2,2],![2,2,1,0,2,1],![2,2,1,0,2,0],![2,2,1,0,1,2],![2,2,1,0,1,1],![2,2,1,0,1,0],![2,2,1,0,0,2],![2,2,1,0,0,1],![2,2,1,0,0,0],![2,1,2,2,2,0],![2,1,2,2,1,0],![2,1,2,2,0,2],![2,1,2,2,0,1],![2,1,2,2,0,0],![2,1,2,1,2,0],![2,1,2,1,1,0],![2,1,2,1,0,2],![2,1,2,1,0,1],![2,1,2,1,0,0],![2,1,2,0,2,2],![2,1,2,0,2,1],![2,1,2,0,2,0],![2,1,2,0,1,2],![2,1,2,0,1,1],![2,1,2,0,1,0],![2,1,2,0,0,2],![2,1,2,0,0,1],![2,1,2,0,0,0],![2,1,1,2,2,0],![2,1,1,2,1,0],![2,1,1,2,0,2],![2,1,1,2,0,1],![2,1,1,2,0,0],![2,1,1,1,2,0],![2,1,1,1,1,0],![2,1,1,1,0,2],![2,1,1,1,0,1],![2,1,1,1,0,0],![2,1,1,0,2,2],![2,1,1,0,2,1],![2,1,1,0,2,0],![2,1,1,0,1,2],![2,1,1,0,1,1],![2,1,1,0,1,0],![2,1,1,0,0,2],![2,1,1,0,0,1],![2,1,1,0,0,0],![2,1,0,2,2,2],![2,1,0,2,2,1],![2,1,0,2,2,0],![2,1,0,2,1,2],![2,1,0,2,1,1],![2,1,0,2,1,0],![2,1,0,2,0,2],![2,1,0,2,0,1],![2,1,0,2,0,0],![2,1,0,1,2,2],![2,1,0,1,2,1],![2,1,0,1,2,0],![2,1,0,1,1,2],![2,1,0,1,1,1],![2,1,0,1,1,0],![2,1,0,1,0,2],![2,1,0,1,0,1],![2,1,0,1,0,0],![2,1,0,0,2,2],![2,1,0,0,2,1],![2,1,0,0,2,0],![2,1,0,0,1,2],![2,1,0,0,1,1],![2,1,0,0,1,0],![2,1,0,0,0,2],![2,1,0,0,0,1],![2,1,0,0,0,0]]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
def internal : Fin 90 → Finset E := ![{0,1,2,5,6,9},{0,1,3,5,7,10},{0,1,5,12},{0,1,4,5,8,11},{0,1,5,13},{0,1,5,14},{0,2,3,6,7,12},{0,2,6,10},{0,2,4,6,8,13},{0,2,6,11},{0,2,6,14},{0,3,7,9},{0,9,10,12},{0,4,8,9},{0,9,11,13},{0,9,14},{0,3,4,7,8,14},{0,3,7,11},{0,3,7,13},{0,4,8,10},{0,10,11,14},{0,10,13},{0,4,8,12},{0,11,12},{0,12,13,14},{1,2,3,9,10,12},{1,2,7,9},{1,2,4,9,11,13},{1,2,8,9},{1,2,9,14},{1,3,6,10},{1,6,7,12},{1,4,6,11},{1,6,8,13},{1,6,14},{1,3,4,10,11,14},{1,3,8,10},{1,3,10,13},{1,4,7,11},{1,7,8,14},{1,7,13},{1,4,11,12},{1,8,12},{1,12,13,14},{2,3,5,12},{2,5,7,10},{2,4,5,13},{2,5,8,11},{2,5,14},{3,5,6,9},{5,6,7,9,10,12},{4,5,6,9},{5,6,8,9,11,13},{5,6,9,14},{3,4,5,14},{3,5,8,11},{3,5,13},{4,5,7,10},{5,7,8,10,11,14},{5,7,10,13},{4,5,12},{5,8,11,12},{5,12,13,14},{2,3,4,12,13,14},{2,3,8,12},{2,3,11,12},{2,4,7,13},{2,7,8,14},{2,7,11},{2,4,10,13},{2,8,10},{2,10,11,14},{3,4,6,14},{3,6,8,13},{3,6,11},{4,6,7,12},{6,7,8,12,13,14},{6,7,11,12},{4,6,10},{6,8,10,13},{6,10,11,14},{3,4,9,14},{3,8,9},{3,9,11,13},{4,7,9},{7,8,9,14},{7,9,11,13},{4,9,10,12},{8,9,10,12},{9,10,11,12,13,14}]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem endpts : ∀ x y : V,x≠y → (left (edgeKey x y)=x ∧ right (edgeKey x y)=y) ∨ (left (edgeKey x y)=y ∧ right (edgeKey x y)=x) := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem fourSize : ∀ j,(testFour j).card=4 := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem containsFour : ∀ (j : Fin 15) (x y : V),x≠y → x∈testFour j → y∈testFour j → edgeKey x y∈groups ⟨j.val,by omega⟩ := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem containsStar : ∀ (x y : V),x≠y → edgeKey x y∈groups ⟨15+x.val,by omega⟩ := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem pairInClass : ∀ j (x y : V),x≠y → classes j x=classes j y → edgeKey x y∈internal j := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem properColor : ∀ j,Function.Surjective (classes j) := by decide

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
private theorem resolve (p : E → Prop)
    (c0 : p 0 ∨ p 1 ∨ p 2 ∨ p 5 ∨ p 6 ∨ p 9)
    (c1 : p 0 ∨ p 1 ∨ p 3 ∨ p 5 ∨ p 7 ∨ p 10)
    (c2 : p 0 ∨ p 1 ∨ p 4 ∨ p 5 ∨ p 8 ∨ p 11)
    (c3 : p 0 ∨ p 2 ∨ p 3 ∨ p 6 ∨ p 7 ∨ p 12)
    (c4 : p 0 ∨ p 2 ∨ p 4 ∨ p 6 ∨ p 8 ∨ p 13)
    (c5 : p 0 ∨ p 3 ∨ p 4 ∨ p 7 ∨ p 8 ∨ p 14)
    (c6 : p 1 ∨ p 2 ∨ p 3 ∨ p 9 ∨ p 10 ∨ p 12)
    (c7 : p 1 ∨ p 2 ∨ p 4 ∨ p 9 ∨ p 11 ∨ p 13)
    (c8 : p 1 ∨ p 3 ∨ p 4 ∨ p 10 ∨ p 11 ∨ p 14)
    (c9 : p 2 ∨ p 3 ∨ p 4 ∨ p 12 ∨ p 13 ∨ p 14)
    (c10 : p 5 ∨ p 6 ∨ p 7 ∨ p 9 ∨ p 10 ∨ p 12)
    (c11 : p 5 ∨ p 6 ∨ p 8 ∨ p 9 ∨ p 11 ∨ p 13)
    (c12 : p 5 ∨ p 7 ∨ p 8 ∨ p 10 ∨ p 11 ∨ p 14)
    (c13 : p 6 ∨ p 7 ∨ p 8 ∨ p 12 ∨ p 13 ∨ p 14)
    (c14 : p 9 ∨ p 10 ∨ p 11 ∨ p 12 ∨ p 13 ∨ p 14)
    (c15 : p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4)
    (c16 : p 0 ∨ p 5 ∨ p 6 ∨ p 7 ∨ p 8)
    (c17 : p 1 ∨ p 5 ∨ p 9 ∨ p 10 ∨ p 11)
    (c18 : p 2 ∨ p 6 ∨ p 9 ∨ p 12 ∨ p 13)
    (c19 : p 3 ∨ p 7 ∨ p 10 ∨ p 12 ∨ p 14)
    (c20 : p 4 ∨ p 8 ∨ p 11 ∨ p 13 ∨ p 14)
    (c21 : ¬p 0 ∨ ¬p 1 ∨ ¬p 2 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c22 : ¬p 0 ∨ ¬p 1 ∨ ¬p 3 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c23 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 12)
    (c24 : ¬p 0 ∨ ¬p 1 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c25 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 13)
    (c26 : ¬p 0 ∨ ¬p 1 ∨ ¬p 5 ∨ ¬p 14)
    (c27 : ¬p 0 ∨ ¬p 2 ∨ ¬p 3 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c28 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 10)
    (c29 : ¬p 0 ∨ ¬p 2 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c30 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 11)
    (c31 : ¬p 0 ∨ ¬p 2 ∨ ¬p 6 ∨ ¬p 14)
    (c32 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 9)
    (c33 : ¬p 0 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c34 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 9)
    (c35 : ¬p 0 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c36 : ¬p 0 ∨ ¬p 9 ∨ ¬p 14)
    (c37 : ¬p 0 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c38 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 11)
    (c39 : ¬p 0 ∨ ¬p 3 ∨ ¬p 7 ∨ ¬p 13)
    (c40 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 10)
    (c41 : ¬p 0 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c42 : ¬p 0 ∨ ¬p 10 ∨ ¬p 13)
    (c43 : ¬p 0 ∨ ¬p 4 ∨ ¬p 8 ∨ ¬p 12)
    (c44 : ¬p 0 ∨ ¬p 11 ∨ ¬p 12)
    (c45 : ¬p 0 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c46 : ¬p 1 ∨ ¬p 2 ∨ ¬p 3 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c47 : ¬p 1 ∨ ¬p 2 ∨ ¬p 7 ∨ ¬p 9)
    (c48 : ¬p 1 ∨ ¬p 2 ∨ ¬p 4 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c49 : ¬p 1 ∨ ¬p 2 ∨ ¬p 8 ∨ ¬p 9)
    (c50 : ¬p 1 ∨ ¬p 2 ∨ ¬p 9 ∨ ¬p 14)
    (c51 : ¬p 1 ∨ ¬p 3 ∨ ¬p 6 ∨ ¬p 10)
    (c52 : ¬p 1 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c53 : ¬p 1 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 11)
    (c54 : ¬p 1 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c55 : ¬p 1 ∨ ¬p 6 ∨ ¬p 14)
    (c56 : ¬p 1 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c57 : ¬p 1 ∨ ¬p 3 ∨ ¬p 8 ∨ ¬p 10)
    (c58 : ¬p 1 ∨ ¬p 3 ∨ ¬p 10 ∨ ¬p 13)
    (c59 : ¬p 1 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 11)
    (c60 : ¬p 1 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c61 : ¬p 1 ∨ ¬p 7 ∨ ¬p 13)
    (c62 : ¬p 1 ∨ ¬p 4 ∨ ¬p 11 ∨ ¬p 12)
    (c63 : ¬p 1 ∨ ¬p 8 ∨ ¬p 12)
    (c64 : ¬p 1 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c65 : ¬p 2 ∨ ¬p 3 ∨ ¬p 5 ∨ ¬p 12)
    (c66 : ¬p 2 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c67 : ¬p 2 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 13)
    (c68 : ¬p 2 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c69 : ¬p 2 ∨ ¬p 5 ∨ ¬p 14)
    (c70 : ¬p 3 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c71 : ¬p 5 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c72 : ¬p 4 ∨ ¬p 5 ∨ ¬p 6 ∨ ¬p 9)
    (c73 : ¬p 5 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c74 : ¬p 5 ∨ ¬p 6 ∨ ¬p 9 ∨ ¬p 14)
    (c75 : ¬p 3 ∨ ¬p 4 ∨ ¬p 5 ∨ ¬p 14)
    (c76 : ¬p 3 ∨ ¬p 5 ∨ ¬p 8 ∨ ¬p 11)
    (c77 : ¬p 3 ∨ ¬p 5 ∨ ¬p 13)
    (c78 : ¬p 4 ∨ ¬p 5 ∨ ¬p 7 ∨ ¬p 10)
    (c79 : ¬p 5 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c80 : ¬p 5 ∨ ¬p 7 ∨ ¬p 10 ∨ ¬p 13)
    (c81 : ¬p 4 ∨ ¬p 5 ∨ ¬p 12)
    (c82 : ¬p 5 ∨ ¬p 8 ∨ ¬p 11 ∨ ¬p 12)
    (c83 : ¬p 5 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c84 : ¬p 2 ∨ ¬p 3 ∨ ¬p 4 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c85 : ¬p 2 ∨ ¬p 3 ∨ ¬p 8 ∨ ¬p 12)
    (c86 : ¬p 2 ∨ ¬p 3 ∨ ¬p 11 ∨ ¬p 12)
    (c87 : ¬p 2 ∨ ¬p 4 ∨ ¬p 7 ∨ ¬p 13)
    (c88 : ¬p 2 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 14)
    (c89 : ¬p 2 ∨ ¬p 7 ∨ ¬p 11)
    (c90 : ¬p 2 ∨ ¬p 4 ∨ ¬p 10 ∨ ¬p 13)
    (c91 : ¬p 2 ∨ ¬p 8 ∨ ¬p 10)
    (c92 : ¬p 2 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c93 : ¬p 3 ∨ ¬p 4 ∨ ¬p 6 ∨ ¬p 14)
    (c94 : ¬p 3 ∨ ¬p 6 ∨ ¬p 8 ∨ ¬p 13)
    (c95 : ¬p 3 ∨ ¬p 6 ∨ ¬p 11)
    (c96 : ¬p 4 ∨ ¬p 6 ∨ ¬p 7 ∨ ¬p 12)
    (c97 : ¬p 6 ∨ ¬p 7 ∨ ¬p 8 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    (c98 : ¬p 6 ∨ ¬p 7 ∨ ¬p 11 ∨ ¬p 12)
    (c99 : ¬p 4 ∨ ¬p 6 ∨ ¬p 10)
    (c100 : ¬p 6 ∨ ¬p 8 ∨ ¬p 10 ∨ ¬p 13)
    (c101 : ¬p 6 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 14)
    (c102 : ¬p 3 ∨ ¬p 4 ∨ ¬p 9 ∨ ¬p 14)
    (c103 : ¬p 3 ∨ ¬p 8 ∨ ¬p 9)
    (c104 : ¬p 3 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c105 : ¬p 4 ∨ ¬p 7 ∨ ¬p 9)
    (c106 : ¬p 7 ∨ ¬p 8 ∨ ¬p 9 ∨ ¬p 14)
    (c107 : ¬p 7 ∨ ¬p 9 ∨ ¬p 11 ∨ ¬p 13)
    (c108 : ¬p 4 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c109 : ¬p 8 ∨ ¬p 9 ∨ ¬p 10 ∨ ¬p 12)
    (c110 : ¬p 9 ∨ ¬p 10 ∨ ¬p 11 ∨ ¬p 12 ∨ ¬p 13 ∨ ¬p 14)
    : False := by
  classical
  by_cases t0 : p 0
  ·
    by_cases t9 : p 9
    ·
      have f14 : ¬p 14 := Or.elim c36 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => (fun z => z) tail))
      by_cases t3 : p 3
      ·
        have f7 : ¬p 7 := Or.elim c32 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
        have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
        by_cases t11 : p 11
        ·
          have f13 : ¬p 13 := Or.elim c35 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
          have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
          have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
          exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
        · have f11 := t11
          by_cases t5 : p 5
          ·
            have f6 : ¬p 6 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            have t12 : p 12 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f5 := t5
            have t10 : p 10 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
      · have f3 := t3
        by_cases t4 : p 4
        ·
          have f8 : ¬p 8 := Or.elim c34 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail)))
          have f7 : ¬p 7 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
          by_cases t10 : p 10
          ·
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
          · have f10 := t10
            have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            have f11 : ¬p 11 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
            have t5 : p 5 := Or.elim c12 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
        · have f4 := t4
          by_cases t10 : p 10
          ·
            have f12 : ¬p 12 := Or.elim c33 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
            have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
            have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t11 : p 11 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
          · have f10 := t10
            by_cases t11 : p 11
            ·
              have f13 : ¬p 13 := Or.elim c35 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t9))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t7 : p 7 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
            · have f11 := t11
              have t1 : p 1 := Or.elim c8 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              by_cases t7 : p 7
              ·
                have f2 : ¬p 2 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => (False.elim (z t9))) tail)))
                have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t12 : p 12 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
              · have f7 := t7
                have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t8 : p 8 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
    · have f9 := t9
      by_cases t10 : p 10
      ·
        have f13 : ¬p 13 := Or.elim c42 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => (fun z => z) tail))
        by_cases t11 : p 11
        ·
          have f14 : ¬p 14 := Or.elim c41 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
          have f12 : ¬p 12 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail))
          by_cases t2 : p 2
          ·
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f7 : ¬p 7 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
            have t8 : p 8 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
          · have f2 := t2
            have t6 : p 6 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
            have f3 : ¬p 3 := Or.elim c95 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t11))) tail))
            have t4 : p 4 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
        · have f11 := t11
          by_cases t2 : p 2
          ·
            have f6 : ¬p 6 := Or.elim c28 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
            have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
            have f7 : ¬p 7 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
            have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            have t12 : p 12 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
            exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f2 := t2
            by_cases t4 : p 4
            ·
              have f8 : ¬p 8 := Or.elim c40 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail)))
              have f6 : ¬p 6 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t1 : p 1 := Or.elim c7 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              by_cases t6 : p 6
              ·
                have f3 : ¬p 3 := Or.elim c51 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t10))) tail)))
                have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t12 : p 12 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
              · have f6 := t6
                have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
                have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t8 : p 8 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c63 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t12))) tail))
      · have f10 := t10
        by_cases t12 : p 12
        ·
          have f11 : ¬p 11 := Or.elim c44 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
          by_cases t1 : p 1
          ·
            have f5 : ¬p 5 := Or.elim c23 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
            have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
            by_cases t13 : p 13
            ·
              have f14 : ¬p 14 := Or.elim c45 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
            · have f13 := t13
              have t6 : p 6 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f7 : ¬p 7 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail)))
              have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c55 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail))
          · have f1 := t1
            have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
            have f4 : ¬p 4 := Or.elim c81 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail))
            by_cases t13 : p 13
            ·
              have f14 : ¬p 14 := Or.elim c45 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f13 := t13
              have t2 : p 2 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f3 : ¬p 3 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail)))
              have t14 : p 14 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c69 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail))
        · have f12 := t12
          by_cases t11 : p 11
          ·
            by_cases t2 : p 2
            ·
              have f6 : ¬p 6 := Or.elim c30 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
              have f7 : ¬p 7 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
              have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f8 : ¬p 8 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t13 : p 13 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t3 : p 3 := Or.elim c19 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f2 := t2
              by_cases t3 : p 3
              ·
                have f7 : ¬p 7 := Or.elim c38 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail)))
                have f6 : ¬p 6 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t11))) tail))
                have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
              · have f3 := t3
                have t1 : p 1 := Or.elim c6 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                by_cases t6 : p 6
                ·
                  have f4 : ¬p 4 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t11))) tail)))
                  have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                  have t13 : p 13 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                  have t7 : p 7 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                  exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
                · have f6 := t6
                  have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                  have f5 : ¬p 5 := Or.elim c25 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                  have t7 : p 7 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                  exact Or.elim c61 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t13))) tail))
          · have f11 := t11
            by_cases t13 : p 13
            ·
              by_cases t1 : p 1
              ·
                have f5 : ¬p 5 := Or.elim c25 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have f7 : ¬p 7 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail))
                have t6 : p 6 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have f8 : ¬p 8 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c55 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail))
              · have f1 := t1
                have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f3 : ¬p 3 := Or.elim c77 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail))
                have t2 : p 2 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have f4 : ¬p 4 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t14 : p 14 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c69 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail))
            · have f13 := t13
              have t14 : p 14 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => z) tail)))))
              by_cases t1 : p 1
              ·
                have f5 : ¬p 5 := Or.elim c26 (fun z => (False.elim (z t0))) (fun tail => Or.elim tail (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t14))) tail)))
                have f6 : ¬p 6 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t14))) tail))
                have t7 : p 7 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t8 : p 8 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c60 (fun z => ((z t1))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t14))) tail)))
              · have f1 := t1
                have t5 : p 5 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f2 : ¬p 2 := Or.elim c69 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t14))) tail))
                have t3 : p 3 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t4 : p 4 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c75 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail)))
  · have f0 := t0
    by_cases t1 : p 1
    ·
      by_cases t6 : p 6
      ·
        have f14 : ¬p 14 := Or.elim c55 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
        by_cases t3 : p 3
        ·
          have f10 : ¬p 10 := Or.elim c51 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
          have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
          by_cases t8 : p 8
          ·
            have f13 : ¬p 13 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
            have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
            have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
            exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f8 := t8
            by_cases t5 : p 5
            ·
              have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f5 := t5
              have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f12 : ¬p 12 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
        · have f3 := t3
          by_cases t7 : p 7
          ·
            have f12 : ¬p 12 := Or.elim c52 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
            · have f4 := t4
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f9 : ¬p 9 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t8 : p 8 := Or.elim c20 (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
          · have f7 := t7
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c53 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c12 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have f13 : ¬p 13 := Or.elim c54 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t2 : p 2 := Or.elim c9 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t10 : p 10 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
      · have f6 := t6
        by_cases t2 : p 2
        ·
          by_cases t7 : p 7
          ·
            have f9 : ¬p 9 := Or.elim c47 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t8 : p 8
            ·
              have f14 : ¬p 14 := Or.elim c60 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
            · have f8 := t8
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
          · have f7 := t7
            by_cases t8 : p 8
            ·
              have f9 : ¬p 9 := Or.elim c49 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              have t13 : p 13 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t3 : p 3 := Or.elim c19 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f8 := t8
              have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t12 : p 12
              ·
                have f3 : ¬p 3 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail)))
                have t4 : p 4 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
              · have f12 := t12
                have t13 : p 13 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f4 : ¬p 4 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t13))) tail)))
                have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
        · have f2 := t2
          by_cases t7 : p 7
          ·
            have f13 : ¬p 13 := Or.elim c61 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f11 : ¬p 11 := Or.elim c59 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f9 : ¬p 9 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t12 : p 12 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c11 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              exact Or.elim c81 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t12))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              have f14 : ¬p 14 := Or.elim c60 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t3 : p 3 := Or.elim c9 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t9 : p 9 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f7 := t7
            by_cases t12 : p 12
            ·
              have f8 : ¬p 8 := Or.elim c63 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c81 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => (False.elim (z t12))) tail))
              have t13 : p 13 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have f14 : ¬p 14 := Or.elim c64 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t12))) (fun tail => Or.elim tail (fun z => (False.elim (z t13))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
            · have f12 := t12
              have t3 : p 3 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              by_cases t8 : p 8
              ·
                have f10 : ¬p 10 := Or.elim c57 (fun z => (False.elim (z t1))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have f9 : ¬p 9 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
                have t5 : p 5 := Or.elim c10 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t13 : p 13 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c77 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t13))) tail))
              · have f8 := t8
                have t5 : p 5 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
                have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
                have t4 : p 4 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                have t14 : p 14 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c75 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t5))) (fun tail => (fun z => ((z t14))) tail)))
    · have f1 := t1
      by_cases t5 : p 5
      ·
        by_cases t2 : p 2
        ·
          have f14 : ¬p 14 := Or.elim c69 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
          by_cases t3 : p 3
          ·
            have f12 : ¬p 12 := Or.elim c65 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t8 : p 8
            ·
              have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
            · have f8 := t8
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
              · have f6 := t6
                have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have t4 : p 4 := Or.elim c20 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
          · have f3 := t3
            by_cases t4 : p 4
            ·
              have f13 : ¬p 13 := Or.elim c67 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t7 : p 7
              ·
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c14 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
              · have f7 := t7
                have t10 : p 10 := Or.elim c19 (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f14 z))) tail))))
                have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
                have t6 : p 6 := Or.elim c13 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f4 := t4
              by_cases t7 : p 7
              ·
                have f10 : ¬p 10 := Or.elim c66 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
                have t11 : p 11 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c89 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t11))) tail))
              · have f7 := t7
                have t8 : p 8 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                have f11 : ¬p 11 := Or.elim c68 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t10 : p 10 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c91 (fun z => ((z t2))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t10))) tail))
        · have f2 := t2
          by_cases t3 : p 3
          ·
            have f13 : ¬p 13 := Or.elim c77 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f14 : ¬p 14 := Or.elim c75 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail)))
              have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t10 : p 10 := Or.elim c14 (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
              · have f6 := t6
                have t9 : p 9 := Or.elim c18 (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => (fun z => (False.elim (f13 z))) tail))))
                have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
                have t7 : p 7 := Or.elim c13 (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f12 z))) (fun tail => Or.elim tail (fun z => (False.elim (f13 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
            · have f4 := t4
              by_cases t6 : p 6
              ·
                have f9 : ¬p 9 := Or.elim c70 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have t11 : p 11 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
              · have f6 := t6
                have t8 : p 8 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                have f11 : ¬p 11 := Or.elim c76 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t9 : p 9 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f3 := t3
            have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
            have f12 : ¬p 12 := Or.elim c81 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => (fun z => z) tail))
            by_cases t6 : p 6
            ·
              have f9 : ¬p 9 := Or.elim c72 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
              have t10 : p 10 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f6 := t6
              have t7 : p 7 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              have f10 : ¬p 10 := Or.elim c78 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t5))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have t9 : p 9 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
      · have f5 := t5
        by_cases t2 : p 2
        ·
          by_cases t7 : p 7
          ·
            have f11 : ¬p 11 := Or.elim c89 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
            by_cases t4 : p 4
            ·
              have f13 : ¬p 13 := Or.elim c87 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have f9 : ¬p 9 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail))
              have t10 : p 10 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail))))
              have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t6 : p 6 := Or.elim c11 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
              exact Or.elim c99 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t10))) tail))
            · have f4 := t4
              have t8 : p 8 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
              have f14 : ¬p 14 := Or.elim c88 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
              have f10 : ¬p 10 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
              have t3 : p 3 := Or.elim c8 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              have t9 : p 9 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
              exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
          · have f7 := t7
            by_cases t10 : p 10
            ·
              have f8 : ¬p 8 := Or.elim c91 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t6 : p 6 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c99 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => (False.elim (z t10))) tail))
              have t11 : p 11 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have f14 : ¬p 14 := Or.elim c92 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t10))) (fun tail => Or.elim tail (fun z => (False.elim (z t11))) (fun tail => (fun z => z) tail)))
              have t3 : p 3 := Or.elim c5 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
              exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
            · have f10 := t10
              have t3 : p 3 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f10 z))) tail)))))
              by_cases t8 : p 8
              ·
                have f12 : ¬p 12 := Or.elim c85 (fun z => (False.elim (z t2))) (fun tail => Or.elim tail (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have f9 : ¬p 9 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail))
                have t6 : p 6 := Or.elim c10 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
                have t11 : p 11 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f9 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => z) tail))))
                exact Or.elim c95 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t11))) tail))
              · have f8 := t8
                have t6 : p 6 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => (False.elim (f8 z))) tail))))
                have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t4 : p 4 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
                have t14 : p 14 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => z) tail)))))
                exact Or.elim c93 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t6))) (fun tail => (fun z => ((z t14))) tail)))
        · have f2 := t2
          by_cases t6 : p 6
          ·
            by_cases t3 : p 3
            ·
              have f11 : ¬p 11 := Or.elim c95 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              by_cases t4 : p 4
              ·
                have f14 : ¬p 14 := Or.elim c93 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail)))
                have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
                have t9 : p 9 := Or.elim c17 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f11 z))) tail))))
                have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
                have t7 : p 7 := Or.elim c12 (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f14 z))) tail)))))
                exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
              · have f4 := t4
                have t8 : p 8 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f11 z))) tail)))))
                have f13 : ¬p 13 := Or.elim c94 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t8))) (fun tail => (fun z => z) tail)))
                have t9 : p 9 := Or.elim c7 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f11 z))) (fun tail => (fun z => (False.elim (f13 z))) tail)))))
                exact Or.elim c103 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t8))) (fun tail => (fun z => ((z t9))) tail))
            · have f3 := t3
              have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
              have f10 : ¬p 10 := Or.elim c99 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => (fun z => z) tail))
              have t7 : p 7 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f10 z))) tail)))))
              have f12 : ¬p 12 := Or.elim c96 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => (False.elim (z t6))) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => z) tail)))
              have t9 : p 9 := Or.elim c6 (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (f10 z))) (fun tail => (fun z => (False.elim (f12 z))) tail)))))
              exact Or.elim c105 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t7))) (fun tail => (fun z => ((z t9))) tail))
          · have f6 := t6
            have t9 : p 9 := Or.elim c0 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => (fun z => z) tail)))))
            by_cases t3 : p 3
            ·
              have f8 : ¬p 8 := Or.elim c103 (fun z => (False.elim (z t3))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t7 : p 7 := Or.elim c16 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (f8 z))) tail))))
              have f4 : ¬p 4 := Or.elim c105 (fun z => z) (fun tail => Or.elim tail (fun z => (False.elim (z t7))) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t11 : p 11 := Or.elim c2 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              have t13 : p 13 := Or.elim c4 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f4 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f8 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c104 (fun z => ((z t3))) (fun tail => Or.elim tail (fun z => ((z t9))) (fun tail => Or.elim tail (fun z => ((z t11))) (fun tail => (fun z => ((z t13))) tail)))
            · have f3 := t3
              have t4 : p 4 := Or.elim c15 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => (fun z => z) tail))))
              have f7 : ¬p 7 := Or.elim c105 (fun z => (False.elim (z t4))) (fun tail => Or.elim tail (fun z => z) (fun tail => (fun z => (False.elim (z t9))) tail))
              have t10 : p 10 := Or.elim c1 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f1 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f5 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => z) tail)))))
              have t12 : p 12 := Or.elim c3 (fun z => (False.elim (f0 z))) (fun tail => Or.elim tail (fun z => (False.elim (f2 z))) (fun tail => Or.elim tail (fun z => (False.elim (f3 z))) (fun tail => Or.elim tail (fun z => (False.elim (f6 z))) (fun tail => Or.elim tail (fun z => (False.elim (f7 z))) (fun tail => (fun z => z) tail)))))
              exact Or.elim c108 (fun z => ((z t4))) (fun tail => Or.elim tail (fun z => ((z t9))) (fun tail => Or.elim tail (fun z => ((z t10))) (fun tail => (fun z => ((z t12))) tail)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem select (p : E → Prop) (good : ∀ j,∃ i∈groups j,p i) : ∃ j,∀ i∈internal j,p i := by
  classical
  by_contra! blocked
  apply resolve p
  · have h := good 0
    change ∃ i∈({0,1,2,5,6,9} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 1
    change ∃ i∈({0,1,3,5,7,10} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 2
    change ∃ i∈({0,1,4,5,8,11} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 3
    change ∃ i∈({0,2,3,6,7,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 4
    change ∃ i∈({0,2,4,6,8,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 5
    change ∃ i∈({0,3,4,7,8,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 6
    change ∃ i∈({1,2,3,9,10,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 7
    change ∃ i∈({1,2,4,9,11,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 8
    change ∃ i∈({1,3,4,10,11,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 9
    change ∃ i∈({2,3,4,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 10
    change ∃ i∈({5,6,7,9,10,12} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 11
    change ∃ i∈({5,6,8,9,11,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 12
    change ∃ i∈({5,7,8,10,11,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 13
    change ∃ i∈({6,7,8,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 14
    change ∃ i∈({9,10,11,12,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 15
    change ∃ i∈({0,1,2,3,4} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 16
    change ∃ i∈({0,5,6,7,8} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 17
    change ∃ i∈({1,5,9,10,11} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 18
    change ∃ i∈({2,6,9,12,13} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 19
    change ∃ i∈({3,7,10,12,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := good 20
    change ∃ i∈({4,8,11,13,14} : Finset E),p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 0
    change ∃ i∈({0,1,2,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 1
    change ∃ i∈({0,1,3,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 2
    change ∃ i∈({0,1,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 3
    change ∃ i∈({0,1,4,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 4
    change ∃ i∈({0,1,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 5
    change ∃ i∈({0,1,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 6
    change ∃ i∈({0,2,3,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 7
    change ∃ i∈({0,2,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 8
    change ∃ i∈({0,2,4,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 9
    change ∃ i∈({0,2,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 10
    change ∃ i∈({0,2,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 11
    change ∃ i∈({0,3,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 12
    change ∃ i∈({0,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 13
    change ∃ i∈({0,4,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 14
    change ∃ i∈({0,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 15
    change ∃ i∈({0,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 16
    change ∃ i∈({0,3,4,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 17
    change ∃ i∈({0,3,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 18
    change ∃ i∈({0,3,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 19
    change ∃ i∈({0,4,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 20
    change ∃ i∈({0,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 21
    change ∃ i∈({0,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 22
    change ∃ i∈({0,4,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 23
    change ∃ i∈({0,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 24
    change ∃ i∈({0,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 25
    change ∃ i∈({1,2,3,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 26
    change ∃ i∈({1,2,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 27
    change ∃ i∈({1,2,4,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 28
    change ∃ i∈({1,2,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 29
    change ∃ i∈({1,2,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 30
    change ∃ i∈({1,3,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 31
    change ∃ i∈({1,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 32
    change ∃ i∈({1,4,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 33
    change ∃ i∈({1,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 34
    change ∃ i∈({1,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 35
    change ∃ i∈({1,3,4,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 36
    change ∃ i∈({1,3,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 37
    change ∃ i∈({1,3,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 38
    change ∃ i∈({1,4,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 39
    change ∃ i∈({1,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 40
    change ∃ i∈({1,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 41
    change ∃ i∈({1,4,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 42
    change ∃ i∈({1,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 43
    change ∃ i∈({1,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 44
    change ∃ i∈({2,3,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 45
    change ∃ i∈({2,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 46
    change ∃ i∈({2,4,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 47
    change ∃ i∈({2,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 48
    change ∃ i∈({2,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 49
    change ∃ i∈({3,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 50
    change ∃ i∈({5,6,7,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 51
    change ∃ i∈({4,5,6,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 52
    change ∃ i∈({5,6,8,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 53
    change ∃ i∈({5,6,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 54
    change ∃ i∈({3,4,5,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 55
    change ∃ i∈({3,5,8,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 56
    change ∃ i∈({3,5,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 57
    change ∃ i∈({4,5,7,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 58
    change ∃ i∈({5,7,8,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 59
    change ∃ i∈({5,7,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 60
    change ∃ i∈({4,5,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 61
    change ∃ i∈({5,8,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 62
    change ∃ i∈({5,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 63
    change ∃ i∈({2,3,4,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 64
    change ∃ i∈({2,3,8,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 65
    change ∃ i∈({2,3,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 66
    change ∃ i∈({2,4,7,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 67
    change ∃ i∈({2,7,8,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 68
    change ∃ i∈({2,7,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 69
    change ∃ i∈({2,4,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 70
    change ∃ i∈({2,8,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 71
    change ∃ i∈({2,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 72
    change ∃ i∈({3,4,6,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 73
    change ∃ i∈({3,6,8,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 74
    change ∃ i∈({3,6,11} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 75
    change ∃ i∈({4,6,7,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 76
    change ∃ i∈({6,7,8,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 77
    change ∃ i∈({6,7,11,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 78
    change ∃ i∈({4,6,10} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 79
    change ∃ i∈({6,8,10,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 80
    change ∃ i∈({6,10,11,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 81
    change ∃ i∈({3,4,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 82
    change ∃ i∈({3,8,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 83
    change ∃ i∈({3,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 84
    change ∃ i∈({4,7,9} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 85
    change ∃ i∈({7,8,9,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 86
    change ∃ i∈({7,9,11,13} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 87
    change ∃ i∈({4,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 88
    change ∃ i∈({8,9,10,12} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h
  · have h := blocked 89
    change ∃ i∈({9,10,11,12,13,14} : Finset E),¬p i at h
    simpa only [Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left] using h

end CliqueCert

/- Pin compression from a rank-six original letter and an affine lower bound
on the number of pairs in its fibers. Every bound counts original letters. -/
namespace RankSixBalance
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem fiber_four (b : ℕ) : 4*b ≤ b.choose 2+10 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<4
    · interval_cases b <;> decide
    · omega

/-- A single original letter of rank c merges a pool P with 4n ≤ |P|+10c. -/
theorem kernel_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      4*Fintype.card Q ≤ P.card + 10*(univ.image (fun q => M.step q a)).card ∧
      ∀ S ∈ P, (S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let f := fun q => M.step q a
  let R := univ.image f
  let B := fun i => univ.filter (fun q => f q=i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    exact hij ((mem_filter.mp (hi hx)).2.symm.trans (mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R,(B i).card)=Fintype.card Q := by
    apply Eq.trans (sum_card_fiberwise_eq_card_filter univ R f)
    have e : univ.filter (fun i => f i∈R)=univ := by ext x;simp [R]
    rw [e,card_univ]
  have pool : P.card=∑ i ∈ R,(B i).card.choose 2 := by
    change (R.biUnion C).card=_
    rw [card_biUnion dis]
    simp only [C,card_powersetCard]
  refine ⟨P,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change 4*Fintype.card Q≤P.card+10*R.card
    have h := sum_le_sum (s:=R) (fun i _ => fiber_four (B i).card)
    simpa [← Finset.mul_sum,count,Finset.sum_add_distrib,← pool,Nat.mul_comm R.card 10] using h
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2.trans
      (mem_filter.mp ((mem_powersetCard.mp hi).1 hb)).2.symm
end RankSixBalance

/- Original-letter realizations of the short return group on a rank-six
image. A single hole can escape a specified kernel pair in at most two moves. -/
namespace SixReturnMotion
open Finset MulAction
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
abbrev I := Fin 6
abbrev Perm := Equiv.Perm I

def generator {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : Set Perm :=
  {p | ∃ s : List α, s.length≤k ∧ ∀ i, c (M.evalFrom (e i) s)=p i}

/-- The short return generators supplied by the original table act transitively
as soon as two disjoint invariant pools would exceed the carrier. -/
theorem full_orbit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (einj : Function.Injective e) (entry : ∀ q, M.step q a=e (c q))
    (k : ℕ) (size : Fintype.card Q<6+2*k)
    (perm : ∀ s : List α, s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
    (x : I) : orbit (Subgroup.closure (generator M e c k)) x=Set.univ := by
  classical
  let A := generator M e c k
  let H := Subgroup.closure A
  let row (s : List α) (i : I) := c (M.evalFrom (e i) s)
  have same (s : List α) (sl : s.length≤k) (i : I) : row s i∈orbit H x ↔ i∈orbit H x := by
    let a := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (perm s sl))
    have ha : a ∈ A := ⟨s,sl,fun _ => rfl⟩
    let g : H := ⟨a,Subgroup.subset_closure ha⟩
    change g • i ∈ orbit H x ↔ i∈orbit H x
    rw [←orbit_eq_iff,←orbit_eq_iff,orbit_smul]
  by_contra proper
  let X := (orbit H x).toFinset
  have mem (i : I) : i∈X ↔ i∈orbit H x := Set.mem_toFinset
  have ne : X.Nonempty := ⟨x,(mem x).mpr (mem_orbit_self _)⟩
  have ne' : Xᶜ.Nonempty := by
    obtain ⟨i,h⟩ : ∃ i : I, i∉orbit H x := by by_contra! all;exact proper (Set.eq_univ_of_forall all)
    exact ⟨i,mem_compl.mpr (fun hi => h ((mem _).mp hi))⟩
  have dis : Disjoint (X.image e) (Xᶜ.image e) := by
    apply disjoint_left.mpr
    intro q hl hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨j,hj,h⟩ := mem_image.mp hr
    exact (mem_compl.mp hj) ((einj h).symm ▸ hi)
  have bound := short_return_cut M reach a (X.image e) (Xᶜ.image e) (ne.image _) (ne'.image _) dis k
    (by
      intro q hq w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      rw [entry]
      exact mem_image.mpr ⟨row w i,(mem _).mpr ((same w hw i).mpr ((mem _).mp hi)),rfl⟩)
    (by
      intro q hq w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      rw [entry]
      exact mem_image.mpr ⟨row w i,mem_compl.mpr (fun h => mem_compl.mp hi
        ((mem i).mpr ((same w hw i).mp ((mem _).mp h)))),rfl⟩)
  rw [card_image_of_injective _ einj,card_image_of_injective _ einj,card_compl,Fintype.card_fin] at bound
  have le : X.card≤6 := by simpa using X.card_le_univ
  omega

def action (A : Set Perm) : DFA A I where
  start := 0
  step i p := p.val i
  accept := Set.univ

theorem positive (A : Set Perm) (g : Subgroup.closure A) :
    ∃ w : List A, ∀ i, (action A).evalFrom i w=g.val i := by
  have member : g.val∈Submonoid.closure A := by rw [←Subgroup.closure_toSubmonoid_of_finite];exact g.property
  generalize he : g.val=b at member ⊢
  clear he g
  induction member using Submonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a,ha⟩],fun _ => rfl⟩
  | one => exact ⟨[],fun _ => rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨s,hs⟩ := ia
    obtain ⟨t,ht⟩ := ib
    exact ⟨t++s,fun _ => by rw [DFA.evalFrom_of_append,ht,hs];rfl⟩

theorem eval_perm (A : Set Perm) (w : List A) : ∃ p : Perm, ∀ i, (action A).evalFrom i w=p i := by
  induction w with
  | nil => exact ⟨1,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨a.val.trans p,fun i => h (a.val i)⟩

theorem raw_word {α Q : Type*} (M : DFA α Q) (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q, M.step q a=e (c q)) (k : ℕ) (w : List (generator M e c k)) :
    ∃ t : List α, t.length≤(k+1)*w.length ∧ ∀ i, M.evalFrom (e i) t=e ((action _).evalFrom i w) := by
  induction w with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨v,vl,h⟩ := b.property
    obtain ⟨t,tl,h'⟩ := ih
    refine ⟨(v++[a])++t,by simp only [List.length_append,List.length_nil,List.length_cons,Nat.mul_succ];omega,?_⟩
    intro i
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.evalFrom (M.step (M.evalFrom (e i) v) a) t=_
    rw [entry,h,h'];rfl

/-- Move the unique missing representative outside a prescribed kernel pair
by at most two positive generating letters. -/
theorem one_hole (A : Set Perm) (holes : Finset I) (hc : holes.card≤2)
    (i : I) (full : orbit (Subgroup.closure A) i=Set.univ) :
    ∃ w : List A, w.length≤2 ∧ (action A).evalFrom i w∉holes := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : I, j∉holes := by
    by_contra! all
    have eq := eq_univ_of_forall all
    simp [eq] at hc
  obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := full ▸ Set.mem_univ _
  change g.val i=j at hg
  obtain ⟨v,hv⟩ := positive A g
  obtain ⟨w,out,wl⟩ := short_exit (action A) i holes ⟨v,by rw [hv,hg];exact hj⟩
  exact ⟨w,wl.trans hc,out⟩

end SixReturnMotion

/- A directed avoidance argument for two holes on six points. In a transitive
permutation table they can avoid a prescribed pair within five positive moves. -/
namespace TwoHoleEscape
open Finset SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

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

theorem moves {A : Set Perm} (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A, w.length≤5 ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  let D := action A
  let pre (v : List A) := univ.filter (fun i => D.evalFrom i v ∈ F)
  let B := univ.filter (fun E : Finset I => ∃ v : List A, v.length≤2 ∧ pre v=E)
  have pre_mem (v : List A) (vl : v.length≤2) : pre v∈B := mem_filter.mpr ⟨mem_univ _,v,vl,rfl⟩
  have pre_iff (v : List A) (i : I) : i∈pre v ↔ D.evalFrom i v∈F := by simp [pre]
  have sizes (E) (hE : E∈B) : E.card=2 := by
    obtain ⟨v,_,rfl⟩ := (mem_filter.mp hE).2
    obtain ⟨p,hp⟩ := eval_perm A v
    have eq : pre v=F.image p.symm := by
      ext i
      rw [pre_iff,hp]
      exact ⟨fun h => mem_image.mpr ⟨p i,h,p.symm_apply_apply i⟩,fun h => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h;simpa using hj⟩
    rw [eq,card_image_of_injective _ p.symm.injective,forbid]
  have noCommon (i : I) : ∃ E∈B,i∉E := by
    by_contra! all
    have proper : F≠univ := by intro eq; rw [eq,card_univ,Fintype.card_fin] at forbid;omega
    have ball := short_ball D reach {i} F (by simp) proper 2 (by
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
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty := card_pos.mp (by rw [card_compl];simp;omega)
    have ball := short_ball D reach Cᶜ Fᶜ cn cf 2 (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (cover _ (pre_mem w wl) ((pre_iff w x).mpr h))))
    rw [card_compl,card_compl,forbid] at ball
    simp at ball
    omega
  obtain ⟨E,hE,G,hG,dc⟩ := dis
  have upper : (E∪G).card≤4 := by rw [card_union_of_disjoint dc,sizes _ hE,sizes _ hG]
  have proper : E∪G≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at upper;omega
  obtain ⟨u,uL,escape⟩ : ∃ u : List A, u.length≤3 ∧ ∃ i∈H, D.evalFrom i u∉E∪G := by
    by_contra! all
    have ball := short_ball D reach H (E∪G) (card_pos.mp (by omega)) proper 3 (fun x hx w wl => all w wl x hx)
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
  refine ⟨u++v,by simp only [List.length_append];omega,disjoint_left.mpr ?_⟩
  intro x hx xf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp safe (mem_image_of_mem _ hj) ((pre_iff v _).mpr (by simpa [DFA.evalFrom_of_append,D] using xf))

end TwoHoleEscape

/- Weighted point-ball growth for a transitive menu whose cheaper part has
no two properly nested nonempty proper invariant sets. An expanding ball can
need an expensive move at most once. -/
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

/- Positive two-hole avoidance with separately budgeted two-layer and
three-layer point growth. -/
namespace WeightedHoleEscape
open SixReturnMotion WeightedBallGrowth Finset

theorem moves {A : Set Perm} (p : A → ℕ) (b t : ℕ)
    (two : Growth (action A) p b 2) (three : Growth (action A) p t 3)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A, cost p w≤t+b ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  let D := action A
  let pre (v : List A) := univ.filter (fun i => D.evalFrom i v ∈ F)
  let B := univ.filter (fun E : Finset I => ∃ v : List A, cost p v≤b ∧ pre v=E)
  have pre_mem (v : List A) (vl : cost p v≤b) : pre v∈B := mem_filter.mpr ⟨mem_univ _,v,vl,rfl⟩
  have pre_iff (v : List A) (i : I) : i∈pre v ↔ D.evalFrom i v∈F := by simp [pre]
  have sizes (E) (hE : E∈B) : E.card=2 := by
    obtain ⟨v,_,rfl⟩ := (mem_filter.mp hE).2
    obtain ⟨p,hp⟩ := eval_perm A v
    have eq : pre v=F.image p.symm := by
      ext i
      rw [pre_iff,hp]
      exact ⟨fun h => mem_image.mpr ⟨p i,h,p.symm_apply_apply i⟩,fun h => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h;simpa using hj⟩
    rw [eq,card_image_of_injective _ p.symm.injective,forbid]
  have noCommon (i : I) : ∃ E∈B,i∉E := by
    by_contra! all
    have proper : F≠univ := by intro eq; rw [eq,card_univ,Fintype.card_fin] at forbid;omega
    have ball := two {i} F (by simp) proper (by
      intro x hx w wl; have hx' : x=i := by simpa using hx
      exact hx' ▸ (pre_iff w i).mp (all _ (pre_mem w wl)))
    rw [card_singleton,forbid] at ball
    omega
  have dis : ∃ E∈B,∃ G∈B,Disjoint E G := by
    by_contra! meet
    have inter (E) (hE : E∈B) (G) (hG : G∈B) : (E∩G).Nonempty := by
      exact not_disjoint_iff_nonempty_inter.mp (meet E hE G hG)
    obtain ⟨C,cardC,cover⟩ := TwoHoleEscape.triangle B ⟨_,pre_mem [] (by simp)⟩ sizes noCommon inter
    have cf : Fᶜ≠univ := by
      intro eq;have h := congrArg Finset.card eq
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty := card_pos.mp (by rw [card_compl];simp;omega)
    have ball := two Cᶜ Fᶜ cn cf (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (cover _ (pre_mem w wl) ((pre_iff w x).mpr h))))
    rw [card_compl,card_compl,forbid] at ball
    simp at ball
    omega
  obtain ⟨E,hE,G,hG,dc⟩ := dis
  have upper : (E∪G).card≤4 := by rw [card_union_of_disjoint dc,sizes _ hE,sizes _ hG]
  have proper : E∪G≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at upper;omega
  obtain ⟨u,uL,escape⟩ : ∃ u : List A, cost p u≤t ∧ ∃ i∈H, D.evalFrom i u∉E∪G := by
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
  exact disjoint_left.mp safe (mem_image_of_mem _ hj) ((pre_iff v _).mpr (by simpa [DFA.evalFrom_of_append,D] using xf))

end WeightedHoleEscape

/- Apply the hole routes to two successive compressions on a six-point image,
charging for every generator and singular gate in original input letters. -/
namespace AdaptiveSixGate
open Finset MulAction SixReturnMotion WeightedBallGrowth

theorem shorten {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L b c : ℕ) (two : Growth (action A) p b 2) (three : Growth (action A) p c 3)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card=5 ∨ R.card=4) :
    ∃ (t : List α) (T : Finset I), t.length≤(if R.card=5 then L else c+b)+h.length ∧
      T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
  classical
  let F : Finset I := {x,y}
  have ff : F.card=2 := card_pair xy
  obtain ⟨v,vl,safe⟩ : ∃ v : List A, cost p v≤(if R.card=5 then L else c+b) ∧
      Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
    rcases size with five|four
    · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
      obtain ⟨i,eq⟩ := card_eq_one.mp one
      obtain ⟨v,vl,out⟩ := single i F ff
      exact ⟨v,by simpa [five] using vl,by simpa [eq] using out⟩
    · have twoCard : Rᶜ.card=2 := by rw [card_compl,four];rfl
      obtain ⟨v,vl,safe⟩ := WeightedHoleEscape.moves p b c two three Rᶜ F twoCard ff
      exact ⟨v,by simpa [four] using vl,safe⟩
  obtain ⟨perm,hp⟩ := eval_perm A v
  obtain ⟨u,ul,act⟩ := raw v
  let V := R.image perm
  have covers (i : I) (hi : i∈F) : i∈V := by
    apply mem_image.mpr
    refine ⟨perm.symm i,?_,perm.apply_symm_apply _⟩
    by_contra out
    exact disjoint_left.mp safe (mem_image.mpr ⟨perm.symm i,mem_compl.mpr out,by rw [hp,perm.apply_symm_apply]⟩) hi
  have loss : (V.image s).card<V.card := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    have inj := injOn_of_card_image_eq eq
    exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
  have rv : V.card=R.card := card_image_of_injective _ perm.injective
  refine ⟨u++h,V.image s,?_,by omega,?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add_right (ul.trans vl) _
  · intro i hi
    refine ⟨s (perm i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
    rw [DFA.evalFrom_of_append,act,hp,gate]

end AdaptiveSixGate

/- Three properly nested colors would require three disjoint physical
pools, each larger than its representative set by the cheap return radius. -/
namespace ThreePoolGrowth
open Finset SixReturnMotion WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem no_chain {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (einj : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (n : Fintype.card Q<6+3*l)
    (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s))) :
    ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X →
      Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Y → False := by
  classical
  intro X Y xnon xy yp sx sy
  let row (s : List α) (i : I) := c (M.evalFrom (e i) s)
  have reflected (Z : Finset I) (st : Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Z)
      (s : List α) (sl : s.length≤l) (i : I) : row s i∈Z ↔ i∈ Z := by
    let g := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (bij s (sl.trans lk)))
    have gk : g∈generator M e c k := ⟨s,sl.trans lk,fun _ => rfl⟩
    have gl : g∈generator M e c l := ⟨s,sl,fun _ => rfl⟩
    have into : Z.image (row s)⊆Z := image_subset_iff.mpr (fun j hj => st j hj ⟨g,gk⟩ gl)
    have eq : Z.image (row s)=Z := eq_of_subset_of_card_le into (by rw [card_image_of_injective _ (bij s (sl.trans lk))])
    constructor
    · intro h;rw [←eq] at h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (bij s (sl.trans lk) he) ▸ hj
    · exact fun z => into (mem_image_of_mem _ z)
  let pool (Z : Finset I) := univ.filter (fun q : Q => c q∈Z)
  have growPool (Z : Finset I) (ne : Z.Nonempty) (proper : Z≠univ)
      (pres : ∀ s : List α,s.length≤l → ∀ i∈Z,row s i∈Z) : Z.card+l≤(pool Z).card := by
    have s0 := bij [] (by simp)
    have onto := (Finite.injective_iff_bijective.mp s0).surjective
    obtain ⟨j,hj⟩ : ∃ j : I,j∉Z := by by_contra! h;exact proper (eq_univ_of_forall h)
    obtain ⟨i,hi⟩ := onto j
    have np : pool Z≠univ := by
      intro eq
      have hh : e i∈pool Z := eq ▸ mem_univ _
      exact hj (hi ▸ (mem_filter.mp hh).2)
    have h := short_ball M reach (Z.image e) (pool Z) (ne.image _) np l (by
      intro q hq s sl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,pres s sl i hi⟩)
    rwa [card_image_of_injective _ einj] at h
  have xsub : X⊆Y := xy.le
  have dx : (Y \ X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xsub).mp xy))
  have ynon : Yᶜ.Nonempty := by by_contra! hh;apply yp;simpa using congrArg (fun T : Finset I => Tᶜ) hh
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => xsub (eq ▸ mem_univ i)))
  have dp : Y \ X≠univ := by
    obtain ⟨i,hi⟩ := xnon
    intro eq;have h : i∈Y \ X := eq ▸ mem_univ _
    exact (mem_sdiff.mp h).2 hi
  have cp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := xnon
    intro eq;have h : i∈Yᶜ := eq ▸ mem_univ _
    exact (mem_compl.mp h) (xsub hi)
  have a1 := growPool X xnon xp (fun s sl i h => (reflected X sx s sl i).mpr h)
  have a2 := growPool (Y \ X) dx dp (by
    intro s sl i hi
    obtain ⟨ay,ax⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(reflected Y sy s sl i).mpr ay,fun h => ax ((reflected X sx s sl i).mp h)⟩)
  have a3 := growPool Yᶜ ynon cp (by
    intro s sl i hi; exact mem_compl.mpr (fun h => mem_compl.mp hi ((reflected Y sy s sl i).mp h)))
  have px : pool X ⊆ pool Y := by
    intro i h;exact mem_filter.mpr ⟨mem_univ _,xsub (mem_filter.mp h).2⟩
  have e1 : pool (Y\X)=pool Y\pool X := by ext q;simp [pool]
  have e2 : pool Yᶜ=(pool Y)ᶜ := by ext q;simp [pool]
  rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xsub] at a2
  rw [e2,card_compl,card_compl,Fintype.card_fin] at a3
  have h1 := card_le_card xsub
  have h2 := card_le_card px
  have h3 := Y.card_le_univ
  have h4 := (pool Y).card_le_univ
  simp only [card_univ,Fintype.card_fin] at h3 h4
  omega

end ThreePoolGrowth

/- Contract the image of the six-state return menu to three representatives
while charging for two singular returns and at most seven inexpensive moves. -/
namespace AdaptiveSixPrefix
open Finset MulAction SixReturnMotion WeightedBallGrowth

theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L B C : ℕ) (two : Growth (action A) p B 2) (three : Growth (action A) p C 3)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤L+B+C+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤C+B+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := AdaptiveSixGate.shorten M e A p L B C two three single raw h s gate x y xy hit V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := AdaptiveSixGate.shorten M e A p L B C two three single raw h s gate x y xy hit R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

end AdaptiveSixPrefix

/- Physical balls of a representative color and the surplus forced when
this color splits under a shorter return menu. -/
namespace PoolBalls
open Finset SixReturnMotion WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

def row {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (w : List α) (i : I) :=
  c (M.evalFrom (e i) w)
def Invar {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) (X : Finset I) :=
  ∀ w : List α,w.length≤k → ∀ i,row M e c w i∈X ↔ i∈X
def pool {Q : Type*} [Fintype Q] (c : Q → I) (X : Finset I) := univ.filter (fun q => c q∈X)
noncomputable def ball {α Q : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (X : Finset I) (j : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun q => ∃ i∈X,∃ w : List α, w.length≤j ∧ M.evalFrom (e i) w=q)

theorem ball_mem {α Q : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (X : Finset I) (j : ℕ) (q : Q) :
    q∈ball M e X j ↔ ∃ i∈X,∃ w : List α,w.length≤j ∧ M.evalFrom (e i) w=q := by
  classical
  simp [ball]

theorem reflected {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I)
    (l k : ℕ) (lk : l≤k) (perm : ∀ s : List α,s.length≤k → Function.Injective (row M e c s))
    (X : Finset I) (st : Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X) :
    Invar M e c l X := by
  intro s sl i
  let r := row M e c s
  let b := Equiv.ofBijective r (Finite.injective_iff_bijective.mp (perm s (sl.trans lk)))
  have bk : b∈generator M e c k := ⟨s,sl.trans lk,fun _ => rfl⟩
  have bl : b∈generator M e c l := ⟨s,sl,fun _ => rfl⟩
  have sub : X.image r ⊆ X := image_subset_iff.mpr (fun t h => st t h ⟨b,bk⟩ bl)
  have eq : X.image r=X := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (perm s (sl.trans lk))])
  constructor
  · intro h; rw [←eq] at h
    obtain ⟨t,ht,hit⟩ := mem_image.mp h
    exact (perm s (sl.trans lk) hit) ▸ ht
  · exact fun h => sub (mem_image_of_mem _ h)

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

/-- If O has at most six extra physical states and is stable for five steps,
two strict short-return colors cannot partition O. -/
theorem no_split {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (einj : Function.Injective e) (onto : Function.Surjective c)
    (O Z : Finset I) (znon : Z.Nonempty) (inc : Z⊂O) (proper : O≠univ)
    (big : Invar M e c 5 O) (small : Invar M e c 2 Z)
    (cap : (pool c O).card≤O.card+6) : False := by
  classical
  let V := O\Z
  have vn : V.Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inc.le).mp inc))
  have subV : V⊆O := sdiff_subset
  have subZ : Z⊆O := inc.le
  have vi : Invar M e c 2 V := by
    intro s sl i
    simp only [V,mem_sdiff,big s (by omega) i,small s sl i]
  have bp : pool c O≠univ := by
    obtain ⟨i,hi⟩ : ∃ i,i∉O := by by_contra! h; exact proper (eq_univ_of_forall h)
    obtain ⟨q,eq⟩ := onto i
    intro hp
    have mem : q∈pool c O := hp ▸ mem_univ _
    exact hi (eq ▸ (mem_filter.mp mem).2)
  let B := ball M e O 2
  have subsetBall (X : Finset I) (sub : X⊆O) (Xinv : Invar M e c 2 X)
      (q : Q) (hq : q∈ball M e X 2) : q∈B ∧ c q∈X := by
    obtain ⟨i,hi,w,wl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    exact ⟨(ball_mem _ _ _ _ _).mpr ⟨i,sub hi,w,wl,rfl⟩,(Xinv w wl i).mpr hi⟩
  have eg (X : Finset I) (xn : X.Nonempty) (sub : X⊆O) (Xinv : Invar M e c 2 X) :
      X.card+2≤(ball M e X 2).card := by
    have notAll : ball M e X 2≠univ := by
      intro eq
      apply bp
      apply eq_univ_of_forall;intro q
      exact mem_filter.mpr ⟨mem_univ _,sub (subsetBall X sub Xinv q (eq ▸ mem_univ _)).2⟩
    have h := short_ball M reach (X.image e) (ball M e X 2) (xn.image _) notAll 2 (by
      rintro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
    rwa [card_image_of_injective _ einj] at h
  have su : Invar M e c 2 O := fun s sl i => big s (by omega) i
  have zball := eg Z znon subZ small
  have vball := eg V vn subV vi
  have dis : Disjoint (ball M e Z 2) (ball M e V 2) := by
    apply disjoint_left.mpr;intro q hz hv
    exact (mem_sdiff.mp (subsetBall V subV vi q hv).2).2 (subsetBall Z subZ small q hz).2
  have union : ball M e Z 2 ∪ ball M e V 2 ⊆ B :=
    union_subset (fun q h => (subsetBall Z subZ small q h).1) (fun q h => (subsetBall V subV vi q h).1)
  have all := card_le_card union
  rw [card_union_of_disjoint dis] at all
  have bn : B.Nonempty := by
    obtain ⟨i,hi⟩ := znon
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,subZ hi,[],by simp,rfl⟩⟩
  have ext := short_ball M reach B (pool c O) bn bp 3 (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := (big (v++w) (by simp;omega) i).mpr hi
    simpa [row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega

end PoolBalls

/- Three invariant cells at radius five in a 22-state table force a
large physical fiber for every point fixed up to radius two. -/
namespace TripleCutBalance
open Finset PoolBalls SixReturnMotion WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

def Fixed {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (i : I) :=
  ∀ w : List α,w.length≤2 → row M e c w i=i

theorem fixed_large {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (n : Fintype.card Q=22) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (einj : Function.Injective e)
    (perm : ∀ s : List α,s.length≤9 → Function.Injective (row M e c s))
    (X Y : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yp : Y≠univ)
    (ix : Invar M e c 5 X) (iy : Invar M e c 5 Y) (i : I) (fix : Fixed M e c i) :
    6≤(pool c {i}).card := by
  classical
  have onto : Function.Surjective c := by
    intro j
    obtain ⟨t,ht⟩ := (Finite.injective_iff_bijective.mp (perm [] (by simp))).surjective j
    exact ⟨e t,ht⟩
  have si : Invar M e c 2 {i} := by
    intro w wl j
    simp only [mem_singleton]
    rw [←fix w wl] at ⊢
    exact ⟨fun h => by rw [(perm w (by omega)) h,fix w wl], fun h => by rw [fix w wl] at h;rw [h]⟩
  have xs : X⊆Y := xy.le
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xs).mp xy))
  have cn : Yᶜ.Nonempty := by by_contra! hh;apply yp;simpa using congrArg (fun T : Finset I => Tᶜ) hh
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun j => xs (eq ▸ mem_univ j)))
  have dp : Y\X≠univ := by
    obtain ⟨j,hj⟩ := xn
    intro eq;have h : j∈Y\X := eq ▸ mem_univ _
    exact (mem_sdiff.mp h).2 hj
  have cp : Yᶜ≠univ := by
    obtain ⟨j,hj⟩ := xn
    intro eq;have h : j∈Yᶜ := eq ▸ mem_univ _
    exact (mem_compl.mp h) (xs hj)
  have idif : Invar M e c 5 (Y\X) := by intro w wl j;simp only [mem_sdiff,ix w wl j,iy w wl j]
  have icom : Invar M e c 5 Yᶜ := by intro w wl j;simp only [mem_compl,iy w wl j]
  have a1 := grow M reach e c einj onto X xn xp 5 ix
  have a2 := grow M reach e c einj onto (Y\X) dn dp 5 idif
  have a3 := grow M reach e c einj onto Yᶜ cn cp 5 icom
  have px : pool c X ⊆ pool c Y := by
    intro q h;exact mem_filter.mpr ⟨mem_univ _,xs (mem_filter.mp h).2⟩
  have e1 : pool c (Y\X)=pool c Y\pool c X := by ext q;simp [pool]
  have e2 : pool c Yᶜ=(pool c Y)ᶜ := by ext q;simp [pool]
  have cells (O : Finset I) (proper : O≠univ) (inv : Invar M e c 5 O) (hi : i∈O)
      (cap : (pool c O).card≤O.card+6) : 6≤(pool c {i}).card := by
    have inc : {i}⊆O := singleton_subset_iff.mpr hi
    by_cases eq : {i}=O
    · have h := grow M reach e c einj onto {i} (singleton_nonempty _) (eq.symm ▸ proper) 5 (eq.symm ▸ inv)
      simpa using h
    · exact (no_split M reach e c einj onto O {i} (singleton_nonempty _) (ssubset_of_subset_of_ne inc eq)
        proper inv si cap).elim
  rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xs] at a2
  rw [e2,card_compl,card_compl,Fintype.card_fin,n] at a3
  have h1 := card_le_card xs
  have h2 := card_le_card px
  have h3 := Y.card_le_univ
  have h4 := (pool c Y).card_le_univ
  simp only [card_univ,Fintype.card_fin,n] at h3 h4
  by_cases hi : i∈X
  · exact cells X xp ix hi (by omega)
  by_cases hy : i∈Y
  · apply cells (Y\X) dp idif (mem_sdiff.mpr ⟨hy,hi⟩)
    rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xs];omega
  · apply cells Yᶜ cp icom (mem_compl.mpr hy)
    rw [e2,card_compl,card_compl,Fintype.card_fin,n];omega

end TripleCutBalance

/- A transitive menu of price P escapes a forbidden pair using at most
one move of price P and one move of price C if its C-menu has at most one
common fixed point. -/
namespace SingleHoleExit
open Finset SixReturnMotion WeightedBallGrowth

def Fixed {A : Set Perm} (short : A → Prop) (i : I) :=
  ∀ a,short a → (action A).step i a=i

def Escapes {A : Set Perm} (p : A → ℕ) (L : ℕ) :=
  ∀ (i : I) (F : Finset I),F.card=2 → ∃ w : List A,cost p w≤L ∧ (action A).evalFrom i w∉F

theorem of_growth {A : Set Perm} (p : A → ℕ) (B : ℕ)
    (two : Growth (action A) p B 2) : Escapes p B := by
  intro i F ff
  by_contra! all
  have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at ff;omega
  have growth := two {i} F (by simp) proper (by
    intro x hx w wl;have hxi : x=i := by simpa using hx
    exact hxi ▸ all w wl)
  rw [card_singleton,ff] at growth;omega

theorem of_fixed {A : Set Perm} (p : A → ℕ) (short : A → Prop) (C P : ℕ)
    (cp : ∀ a,short a → p a≤C) (fp : ∀ a,p a≤P)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (unique : ∀ i j,Fixed short i → Fixed short j → i=j) : Escapes p (P+C) := by
  classical
  intro i F card
  by_cases inside : i∈F
  swap
  · exact ⟨[],by simp,inside⟩
  have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at card;omega
  have form (j : I) (ne : i≠j) (hj : j∈F) : F={i,j} := by
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,inside,hj] : ({i,j}:Finset I)⊆F)
      (by rw [card_pair ne,card])).symm
  by_cases fixed : Fixed short i
  · have ip : ({i}:Finset I)≠univ := by
      intro eq;have hh := congrArg Finset.card eq;simp at hh
    obtain ⟨x,hx,b,mov⟩ := full_can_leave (action A) reach {i} (singleton_nonempty _) ip
    have xi : x=i := mem_singleton.mp hx
    subst x
    let j := (action A).step i b
    have ne : j≠i := fun h => mov (mem_singleton.mpr h)
    by_cases hj : j∈F
    swap
    · exact ⟨[b],by simp;have := fp b;omega,hj⟩
    have jfree : ¬Fixed short j := fun h => ne (unique j i h fixed)
    unfold Fixed at jfree
    push Not at jfree
    obtain ⟨a,cheap,out⟩ := jfree
    have far : (action A).step j a≠i := by
      intro h
      have same : a.val j=a.val i := h.trans (fixed a cheap).symm
      exact ne (a.val.injective same)
    refine ⟨[b,a],by simp;have := cp a cheap;have := fp b;omega,?_⟩
    change (action A).step j a∉F
    rw [form j ne.symm hj]
    simp [far,out]
  · unfold Fixed at fixed
    push Not at fixed
    obtain ⟨b,cheap,mov⟩ := fixed
    let j := (action A).step i b
    have ne : j≠i := mov
    by_cases hj : j∈F
    swap
    · exact ⟨[b],by simp;have := cp b cheap;omega,hj⟩
    obtain ⟨x,hx,a,out⟩ := full_can_leave (action A) reach F ⟨i,inside⟩ proper
    have h : x=i ∨ x=j := by simpa [form j ne.symm hj] using hx
    rcases h with rfl|rfl
    · exact ⟨[a],by simp;have := fp a;omega,out⟩
    · exact ⟨[b,a],by simp;have := cp b cheap;have := fp a;omega,out⟩

end SingleHoleExit

/- Three-level prices for positive return words. A unique fixed point at
radius two saves one expensive move when the first hole avoids a pair. -/
namespace AdaptiveSixRoute
open Finset MulAction SixReturnMotion WeightedBallGrowth

def NoChain {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (l k : ℕ) :=
  ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
    Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X →
    Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Y → False

theorem to_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q, M.step q a=e (c q))
    (l k : ℕ) (tiny : 2≤l) (lk : l≤k) (physical : ∀ x y, ∃ w : List α,M.evalFrom x w=y) (inj : Function.Injective e)
    (chain : NoChain M e c l k)
    (tight : Bool) (unique : tight=true → ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j)
    (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
    (full : ∀ x : I, orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤3 ∧ w.length≤(if tight then k+4 else k+1+(l+1)) + 2*(k+1)+3*(l+1)+3*v.length+4 := by
  classical
  let A := generator M e c k
  let s (i : I) := c (M.evalFrom (e i) v)
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by
    simpa [h,s,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have reach (i j : I) : ∃ w : List A, (action A).evalFrom i w=j := by
    obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans hg⟩
  let R := univ.image s
  have small : R.card≤5 := by
    have bound := R.card_le_univ
    by_contra! big
    have eq : R.card=(univ : Finset I).card := by simp at bound ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩ := bad
  let cheap (b : A) := b.val∈generator M e c l
  let tinyMenu (b : A) := b.val∈generator M e c 2
  let price (b : A) := if tinyMenu b then 3 else if cheap b then l+1 else k+1
  have tp (b : A) (hb : tinyMenu b) : price b≤3 := by simp [price,hb]
  have cp (b : A) (hb : cheap b) : price b≤l+1 := by
    dsimp only [price];split <;> simp_all <;> omega
  have fp (b : A) : price b≤k+1 := by
    by_cases h : tinyMenu b
    · simp [price,h];omega
    by_cases h' : cheap b <;> simp [price,h,h'] <;> omega
  have growth := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega)
    cp fp reach chain
  have single : SingleHoleExit.Escapes price (if tight then k+4 else (k+1)+(l+1)) := by
    cases tight with
    | false => simpa using SingleHoleExit.of_growth price _ (growth 1)
    | true =>
      apply SingleHoleExit.of_fixed price tinyMenu 3 (k+1) tp fp reach
      have bridge (i : I) (fixed : SingleHoleExit.Fixed tinyMenu i) : TripleCutBalance.Fixed M e c i := by
        intro w wl
        let r := PoolBalls.row M e c w
        let b := Equiv.ofBijective r (Finite.injective_iff_bijective.mp (bij w (by omega)))
        have bk : b∈generator M e c k := ⟨w,by omega,fun _ => rfl⟩
        have bt : b∈generator M e c 2 := ⟨w,wl,fun _ => rfl⟩
        exact fixed ⟨b,bk⟩ bt
      exact fun i j fi fj => unique rfl i j (bridge i fi) (bridge j fj)
  have raw (u : List A) : ∃ t : List α,t.length≤cost price u ∧
      ∀ i,M.evalFrom (e i) t=e ((action A).evalFrom i u) := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b u ih =>
      have one : ∃ s : List α, s.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) s)=b.val i := by
        by_cases little : tinyMenu b
        · obtain ⟨s,sl,act⟩ := little
          have eq : price b=3 := by simp [price,show tinyMenu b from ⟨s,sl,act⟩]
          exact ⟨s,by omega,act⟩
        by_cases available : cheap b
        · have eq : price b=l+1 := by simp [price,little,available]
          obtain ⟨s,sl,act⟩ := available
          exact ⟨s,by omega,act⟩
        · obtain ⟨s,sl,act⟩ := b.property
          exact ⟨s,by simp [price,little,available];omega,act⟩
      obtain ⟨s,sl,act⟩ := one
      obtain ⟨t,tl,act'⟩ := ih
      refine ⟨(s++[a])++t,by simp only [cost_cons,List.length_append,List.length_singleton];omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) s) a) t=_
      rw [entry,act,act'];rfl
  obtain ⟨t,T,len,sz,act⟩ := AdaptiveSixPrefix.compress M e A price _ _ _ (growth 1) (growth 2) single raw h s gate x y ne hit R small
  let w := a::(h++t)
  have sub : univ.image (fun q => M.evalFrom q w) ⊆ T.image e := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,eq⟩ := act (s (c p)) (mem_image_of_mem _ (mem_univ _))
    exact mem_image.mpr ⟨j,hj,by simpa [w,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
  refine ⟨w,(card_le_card sub).trans (card_image_le.trans sz),?_⟩
  simp only [w,h,List.length_append,List.length_cons,List.length_nil] at len ⊢
  omega

end AdaptiveSixRoute

/- A kernel edge and all its permutation translates. An inverse menu step
corresponds to prepending the positive original return to a witness. -/
namespace EdgeOrbitSix
open Finset SixReturnMotion WeightedBallGrowth

abbrev Edge := Finset I
abbrev Family := Finset Edge

def push (p : Perm) (U : Edge) := U.image p
def back {A : Set Perm} (b : A) (U : Edge) : Edge := push b.val.symm U
noncomputable def pre (A : Set Perm) (K : Edge) (w : List A) : Edge := by
  classical
  exact univ.filter (fun i => (action A).evalFrom i w∈K)
noncomputable def orbitEdges (A : Set Perm) (K : Edge) : Family := by
  classical
  exact univ.filter (fun U => ∃ w : List A, pre A K w=U)

theorem mem_pre (A : Set Perm) (K : Edge) (w : List A) (i : I) :
    i∈pre A K w ↔ (action A).evalFrom i w∈K := by
  classical
  simp [pre]

theorem mem_push (p : Perm) (U : Edge) (i : I) : i∈push p U ↔ p.symm i∈U := by
  unfold push
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using hj
  · intro h;exact mem_image.mpr ⟨_,h,p.apply_symm_apply _⟩

theorem push_card (p : Perm) (U : Edge) : (push p U).card=U.card := card_image_of_injective _ p.injective
theorem back_inj {A : Set Perm} (b : A) : Function.Injective (back b) := by
  intro U V h
  ext i
  have key := Finset.ext_iff.mp h (b.val.symm i)
  simpa only [back,mem_push,Equiv.symm_symm,Equiv.apply_symm_apply] using key

@[simp] theorem pre_nil (A : Set Perm) (K : Edge) : pre A K []=K := by ext i;exact mem_pre A K [] i
theorem pre_cons (A : Set Perm) (K : Edge) (b : A) (w : List A) : pre A K (b::w)=back b (pre A K w) := by
  ext i
  rw [mem_pre,back,mem_push,mem_pre];rfl

theorem mem_orb (A : Set Perm) (K U : Edge) :
    U∈orbitEdges A K ↔ ∃ w : List A,pre A K w=U := by
  classical
  simp [orbitEdges]

theorem seed (A : Set Perm) (K : Edge) : K∈orbitEdges A K := (mem_orb _ _ _).mpr ⟨[],pre_nil _ _⟩

theorem size (A : Set Perm) (K U : Edge) (h : U∈orbitEdges A K) : U.card=K.card := by
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp h
  clear h
  induction w with
  | nil => rw [pre_nil]
  | cons b w ih => rw [pre_cons,back,push_card]; assumption

theorem back_mem (A : Set Perm) (K : Edge) (U : Edge) (b : A) (hu : U∈orbitEdges A K) :
    back b U∈orbitEdges A K := by
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hu
  exact (mem_orb _ _ _).mpr ⟨b::w,pre_cons _ _ _ _⟩

theorem back_iff {A : Set Perm} (K : Edge) (b : A) (U : Edge) : back b U∈orbitEdges A K ↔ U∈orbitEdges A K := by
  let E := orbitEdges A K
  have sub : E.image (back b)⊆E := image_subset_iff.mpr (fun u hu => back_mem _ _ _ b hu)
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (back_inj b)])
  constructor
  · intro h
    change back b U∈E at h
    rw [←eq] at h
    obtain ⟨V,hV,eq'⟩ := mem_image.mp h
    exact (back_inj b eq') ▸ hV
  · exact back_mem _ _ _ b

theorem can_leave (A : Set Perm) (K : Edge) (X : Family) (start : K∈X)
    (missing : ∃ U∈orbitEdges A K,U∉X) : ∃ U∈X,∃ b : A,back b U∉X := by
  classical
  by_contra! closed
  have stay (w : List A) : pre A K w∈X := by
    induction w with
    | nil => simpa using start
    | cons b w ih => rw [pre_cons];exact closed _ ih b
  obtain ⟨U,hU,out⟩ := missing
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hU
  exact out (stay _)

def StableEdges {A : Set Perm} (cheap : A → Prop) (X : Family) := ∀ U∈X,∀ b,cheap b → back b U∈X

theorem reflect {A : Set Perm} (cheap : A → Prop) (X : Family) (st : StableEdges cheap X)
    (b : A) (bc : cheap b) (U : Edge) : back b U∈X ↔ U∈X := by
  have sub : X.image (back b)⊆X := image_subset_iff.mpr (fun u hu => st u hu b bc)
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (back_inj b)])
  constructor
  · intro h
    rw [←eq] at h
    obtain ⟨V,hV,same⟩ := mem_image.mp h
    exact (back_inj b same) ▸ hV
  · exact fun h => st U h b bc

theorem fixed_unique {A : Set Perm} (cheap : A → Prop)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (U V : Edge) (uc : U.card=2) (vc : V.card=2)
    (fu : ∀ b,cheap b → back b U=U) (fv : ∀ b,cheap b → back b V=V) : U=V := by
  classical
  by_contra ne
  have st (X : Edge) (f : ∀ b,cheap b → back b X=X) : Stable (action A) cheap X := by
    intro i hi b bc
    have eq := Finset.ext_iff.mp (f b bc) i
    exact (by simpa [back,mem_push] using eq : b.val i∈X ↔ i∈X).mpr hi
  have sub : U⊂U∪V := by
    refine ssubset_of_subset_of_ne subset_union_left ?_
    intro eq
    have vu : V⊆U := eq ▸ subset_union_right
    exact ne (eq_of_subset_of_card_le vu (by omega)).symm
  have sm : U∪V≠univ := by
    intro eq
    have h := Finset.card_union_le U V
    rw [eq,card_univ,Fintype.card_fin] at h;omega
  exact chain U (U∪V) (card_pos.mp (by omega)) sub sm (st U fu) (by
    intro i hi b bc
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (st U fu i h b bc)
    · exact mem_union_right _ (st V fv i h b bc))

end EdgeOrbitSix

/- Every four-point set meets a moderately cheap kernel pair. Every point
belongs to one such pair. Together these suffice to color the physical table
with three colors so that colliding colors route to a true kernel edge. -/
namespace ColorBall
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth

theorem cover (adj : I → I → Prop) (sym : ∀ x y,adj x y → adj y x)
    (irr : ∀ x,¬adj x x) (star : ∀ x,∃ y,adj x y)
    (four : ∀ T : Edge,T.card=4 → ∃ x∈T,∃ y∈T,adj x y) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ adj x y := by
  let pt (i : CliqueCert.E) := adj (CliqueCert.left i) (CliqueCert.right i)
  have transfer (x y : I) (ne : x≠y) : pt (CliqueCert.edgeKey x y) ↔ adj x y := by
    unfold pt
    obtain ⟨l,r⟩|⟨l,r⟩ := CliqueCert.endpts x y ne
    · rw [l,r]
    · rw [l,r];exact ⟨sym _ _,sym _ _⟩
  have each (j : Fin 21) : ∃ i∈CliqueCert.groups j,pt i := by
    by_cases small : j.val<15
    · let k : Fin 15 := ⟨j.val,small⟩
      obtain ⟨x,hx,y,hy,ok⟩ := four (CliqueCert.testFour k) (CliqueCert.fourSize k)
      have ne : x≠y := fun eq => irr y (eq ▸ ok)
      exact ⟨_,CliqueCert.containsFour k x y ne hx hy,(transfer x y ne).mpr ok⟩
    · let x : I := ⟨j.val-15,by omega⟩
      obtain ⟨y,ok⟩ := star x
      have ne : x≠y := fun eq => irr y (eq ▸ ok)
      have index : (⟨15+x.val,by dsimp [x];omega⟩:Fin 21)=j := Fin.ext (by dsimp [x];omega)
      exact ⟨_,index ▸ CliqueCert.containsStar x y ne,(transfer x y ne).mpr ok⟩
  obtain ⟨j,all⟩ := CliqueCert.select pt each
  refine ⟨_,CliqueCert.properColor j,?_⟩
  intro x y eq
  by_cases ne : x=y
  · exact Or.inl ne
  · exact Or.inr ((transfer x y ne).mp (all _ (CliqueCert.pairInClass j x y ne eq)))

def CheapPair (A : Set Perm) (p : A → ℕ) (B : ℕ) (K : Edge) (x y : I) : Prop :=
  x≠y ∧ ∃ w : List A,cost p w≤B ∧ pre A K w={x,y}

theorem kernel (A : Set Perm) (p : A → ℕ) (b t v : ℕ)
    (two : Growth (action A) p b 2) (three : Growth (action A) p t 3)
    (four : Growth (action A) p v 4) (room : v≤t+b) (K : Edge) (kk : K.card=2) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p (t+b) K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := WeightedHoleEscape.moves p b t two three Tᶜ K cc kk
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩

end ColorBall

/- Positive two-level return prices, including cheap radii zero and one. -/
namespace TwoPriceSixPrefix
open Finset MulAction SixReturnMotion WeightedBallGrowth

open AdaptiveSixRoute

theorem to_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q, M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k)
    (chain : NoChain M e c l k)
    (full : ∀ x : I, orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ (w : List α) (T : Finset I), T.card≤3 ∧ (∀ q,∃ i∈T,M.evalFrom q w=e i) ∧ w.length≤(k+1+(l+1)) + 2*(k+1)+3*(l+1)+3*v.length+4 := by
  classical
  let A := generator M e c k
  let s (i : I) := c (M.evalFrom (e i) v)
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by
    simpa [h,s,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have reach (i j : I) : ∃ w : List A, (action A).evalFrom i w=j := by
    obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans hg⟩
  let R := univ.image s
  have small : R.card≤5 := by
    have bound := R.card_le_univ
    by_contra! big
    have eq : R.card=(univ : Finset I).card := by simp at bound ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩ := bad
  let cheap (b : A) := b.val∈generator M e c l
  let price (b : A) := if cheap b then l+1 else k+1
  have cp (b : A) (hb : cheap b) : price b≤l+1 := by simp [price,hb]
  have fp (b : A) : price b≤k+1 := by by_cases hb : cheap b <;> simp [price,hb] <;> omega
  have growth := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega)
    cp fp reach chain
  have single : SingleHoleExit.Escapes price ((k+1)+(l+1)) := by
    simpa using SingleHoleExit.of_growth price _ (growth 1)
  have raw (u : List A) : ∃ t : List α,t.length≤cost price u ∧
      ∀ i,M.evalFrom (e i) t=e ((action A).evalFrom i u) := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b u ih =>
      have one : ∃ s : List α, s.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) s)=b.val i := by
        by_cases available : cheap b
        · have eq : price b=l+1 := by simp [price,available]
          obtain ⟨s,sl,act⟩ := available
          exact ⟨s,by omega,act⟩
        · obtain ⟨s,sl,act⟩ := b.property
          exact ⟨s,by simp [price,available];omega,act⟩
      obtain ⟨s,sl,act⟩ := one
      obtain ⟨t,tl,act'⟩ := ih
      refine ⟨(s++[a])++t,by simp only [cost_cons,List.length_append,List.length_singleton];omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) s) a) t=_
      rw [entry,act,act'];rfl
  obtain ⟨t,T,len,sz,act⟩ := AdaptiveSixPrefix.compress M e A price _ _ _ (growth 1) (growth 2) single raw h s gate x y ne hit R small
  let w := a::(h++t)
  have sub : univ.image (fun q => M.evalFrom q w) ⊆ T.image e := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,eq⟩ := act (s (c p)) (mem_image_of_mem _ (mem_univ _))
    exact mem_image.mpr ⟨j,hj,by simpa [w,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
  refine ⟨w,T,sz,?_,?_⟩
  · intro q
    obtain ⟨i,hi,eq⟩ := mem_image.mp (sub (mem_image_of_mem _ (mem_univ q)))
    exact ⟨i,hi,eq.symm⟩
  simp only [w,h,List.length_append,List.length_cons,List.length_nil] at len ⊢
  omega

end TwoPriceSixPrefix

/- A simultaneous first exit from a stable color incurs one distinct physical
state per exiting representative at every earlier positive distance. -/
namespace CrossLayerWitness
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

noncomputable def ball {α Q I : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q)
    (O : Finset I) (k : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun q => ∃ i∈O,∃ v : List α,v.length≤k ∧ M.evalFrom (e i) v=q)

theorem mem_ball {α Q I : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (O : Finset I) (k : ℕ) (q : Q) :
    q∈ball M e O k ↔ ∃ i∈O,∃ v : List α,v.length≤k ∧ M.evalFrom (e i) v=q := by
  classical
  simp [ball]

theorem pay {α Q I : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq I] (M : DFA α Q) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (O T : Finset I) (sub : T⊆O) (k m : ℕ) (km : k≤ m)
    (stable : ∀ v : List α,v.length≤ m → ∀ i∈O,c (M.evalFrom (e i) v)∈O)
    (faith : ∀ v : List α,v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v)))
    (u : List α) (ul : u.length=m+1) (leave : ∀ i∈T,c (M.evalFrom (e i) u)∉O) :
    O.card+k*T.card≤(univ.filter (fun q : Q => c q∈O)).card := by
  classical
  have grow (j : ℕ) (jk : j<k) : (ball M e O j).card+T.card≤(ball M e O (j+1)).card := by
    let f (i : I) := M.evalFrom (e i) (u.take (j+1))
    have vl : (u.take (j+1)).length≤k := by simp;omega
    have fi : Function.Injective f := fun x y h => faith _ vl (congrArg c h)
    have free : Disjoint (ball M e O j) (T.image f) := by
      apply disjoint_left.mpr
      intro q small next
      obtain ⟨i,hi,rfl⟩ := mem_image.mp next
      obtain ⟨z,hz,w,wl,eq⟩ := (mem_ball _ _ _ _ _).mp small
      have len : (w++u.drop (j+1)).length≤ m := by simp;omega
      have ok := stable (w++u.drop (j+1)) len z hz
      rw [DFA.evalFrom_of_append,eq] at ok
      dsimp [f] at ok
      rw [←DFA.evalFrom_of_append,List.take_append_drop] at ok
      exact leave i hi ok
    have incl : ball M e O j ∪ T.image f ⊆ ball M e O (j+1) := by
      intro q h
      rcases mem_union.mp h with old|new
      · obtain ⟨i,hi,v,vl,eq⟩ := (mem_ball _ _ _ _ _).mp old
        exact (mem_ball _ _ _ _ _).mpr ⟨i,hi,v,by omega,eq⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp new
        exact (mem_ball _ _ _ _ _).mpr ⟨i,sub hi,_,List.length_take_le _ _,rfl⟩
    have total := card_le_card incl
    rwa [card_union_of_disjoint free,card_image_of_injective _ fi] at total
  have count (j : ℕ) (jk : j≤k) : O.card+j*T.card≤(ball M e O j).card := by
    induction j with
    | zero =>
      have map : O.image e⊆ball M e O 0 := by
        intro q h;obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_ball _ _ _ _ _).mpr ⟨i,hi,[],by simp,rfl⟩
      simpa [card_image_of_injective _ ei] using card_le_card map
    | succ j ih =>
      have a := ih (by omega)
      have b := grow j (by omega)
      rw [Nat.succ_mul];omega
  have final : ball M e O k⊆univ.filter (fun q : Q => c q∈O) := by
    intro q h
    obtain ⟨i,hi,v,vl,rfl⟩ := (mem_ball _ _ _ _ _).mp h
    exact mem_filter.mpr ⟨mem_univ _,stable v (vl.trans km) i hi⟩
  exact (count k le_rfl).trans (card_le_card final)

end CrossLayerWitness

/- Subset-to-point navigation inside a single orbit. The row price is
measured throughout in the original alphabet. -/
namespace PoolRows
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {I : Type*}

def Row {α Q : Type*} (M : DFA α Q) (e : I → Q) (f : I → I) (B : ℕ) : Prop :=
  ∃ w : List α,w.length≤B ∧ ∀ i,M.evalFrom (e i) w=e (f i)

theorem comp {α Q : Type*} {M : DFA α Q} {e : I → Q} {f g : I → I} {C D : ℕ}
    (r : Row M e f C) (s : Row M e g D) : Row M e (g ∘ f) (C+D) := by
  obtain ⟨v,vl,vh⟩ := r;obtain ⟨w,wl,wh⟩ := s
  exact ⟨v++w,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,vh,wh];rfl⟩

def gen {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : Set (Equiv.Perm I) :=
  {p | ∃ w : List α,w.length≤k ∧ ∀ i,c (M.evalFrom (e i) w)=p i}

def action (A : Set (Equiv.Perm I)) (start : I) : DFA A I where
  start := start
  step i p := p.val i
  accept := Set.univ

theorem positive [Fintype I] (A : Set (Equiv.Perm I)) (start : I) (g : Subgroup.closure A) :
    ∃ w : List A,∀ i,(action A start).evalFrom i w=g.val i := by
  have member : g.val∈Submonoid.closure A := by rw [←Subgroup.closure_toSubmonoid_of_finite];exact g.property
  generalize he : g.val=b at member ⊢
  clear he g
  induction member using Submonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a,ha⟩],fun _ => rfl⟩
  | one => exact ⟨[],fun _ => rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨s,hs⟩ := ia;obtain ⟨t,ht⟩ := ib
    exact ⟨t++s,fun _ => by rw [DFA.evalFrom_of_append,ht,hs];rfl⟩

theorem realize {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set (Equiv.Perm I)) (C : ℕ)
    (raw : ∀ g∈A,Row M e g C) (start : I) (w : List A) :
    ∃ p : Equiv.Perm I,(∀ i,(action A start).evalFrom i w=p i) ∧ Row M e p (w.length*C) := by
  induction w with
  | nil => exact ⟨1,fun _ => rfl,[],by simp,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨p,ap,rp⟩ := ih
    obtain ⟨v,vl,acts⟩ := comp (raw a.val a.property) rp
    exact ⟨a.val.trans p,fun i => ap (a.val i),v,by simp [Nat.succ_mul];omega,acts⟩

def Nav {α Q : Type*} [DecidableEq I] (M : DFA α Q) (e : I → Q) (O : Finset I) (A : ℕ) : Prop :=
  ∀ (X : Finset I),X.Nonempty → X⊆O → ∀ b∈O,∃ g : Equiv.Perm I,
    Row M e g ((O.card-X.card)*A) ∧ (∀ i,g i∈O ↔ i∈O) ∧ b∈X.image g

theorem in_orbit {α Q : Type*} [Fintype I] [DecidableEq I] (M : DFA α Q) (e : I → Q)
    (A : Set (Equiv.Perm I)) (C : ℕ) (raw : ∀ g∈A,Row M e g C) (O : Finset I)
    (keep : ∀ g∈A,∀ i,g i∈O ↔ i∈O)
    (reach : ∀ i∈O,∀ j∈O,j∈MulAction.orbit (Subgroup.closure A) i) : Nav M e O C := by
  classical
  intro X xn xo b bo
  let D := action A b
  let A' : DFA A O := {start:=⟨b,bo⟩,accept:=Set.univ,step:=fun x g => ⟨g.val x.val,(keep g.val g.property x.val).mpr x.property⟩}
  have lift (x : O) (w : List A) : (A'.evalFrom x w).val=D.evalFrom x.val w := by
    induction w generalizing x with
    | nil => rfl
    | cons g w ih => exact ih (A'.step x g)
  have strong (x y : O) : ∃ w : List A,A'.evalFrom x w=y := by
    obtain ⟨g,eq⟩ := reach x.val x.property y.val y.property
    obtain ⟨w,act⟩ := positive A b g
    exact ⟨w,Subtype.ext ((lift x w).trans ((act x.val).trans eq))⟩
  let T := univ.filter (fun x : O => x.val∈X)
  have into : T.image Subtype.val=X := by ext i;simpa [T] using xo (x:=i)
  have tc : T.card=X.card := by rw [←into,card_image_of_injective _ Subtype.val_injective]
  have tn : T.Nonempty := by rw [←card_pos,tc];exact xn.card_pos
  let y : O := ⟨b,bo⟩
  have some : ∃ x∈T,∃ w : List A,w.length≤O.card-X.card ∧ A'.evalFrom x w=y := by
    by_contra! bad
    let E : Finset O := univ.erase y
    have ep : E≠univ := by
      intro eq
      have hy : y∈E := eq ▸ mem_univ y
      exact notMem_erase y univ hy
    have h := short_ball A' strong T E tn ep (O.card-X.card) (by
      intro x hx w wl;exact mem_erase.mpr ⟨bad x hx w wl,mem_univ _⟩)
    have ec : E.card=O.card-1 := by simp [E,Fintype.card_coe]
    have le := card_le_card xo
    have po : 0<O.card := card_pos.mpr ⟨b,bo⟩
    omega
  obtain ⟨x,hx,w,wl,hit⟩ := some
  obtain ⟨g,act,z,zl,rawg⟩ := realize M e A C raw b w
  have stay (i : I) (u : List A) : D.evalFrom i u∈O ↔ i∈O := by
    induction u generalizing i with
    | nil => rfl
    | cons a u ih => exact (ih (a.val i)).trans (keep a.val a.property i)
  refine ⟨g,⟨z,zl.trans (Nat.mul_le_mul_right _ wl),rawg⟩,fun i => (act i) ▸ stay i w,?_⟩
  exact mem_image.mpr ⟨x.val,(mem_filter.mp hx).2,((act x.val).symm.trans (lift x w).symm).trans (congrArg Subtype.val hit)⟩

end PoolRows

/- Domain and image bookkeeping for a rank-one-defect row, including two
consecutive gates separated by a permutation of the surviving labels. -/
namespace DefectRow
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Witness (s : I → I) where
  missed : I
  ker : Finset I
  size : ker.card=2
  same : ∀ i∈ker,∀ j∈ker,s i=s j
  only : ∀ i j,i≠j → s i=s j → i∈ker ∧ j∈ker
  range : univ.image s=univ.erase missed

theorem witness (f : I → I) (rank : (univ.image f).card+1=Fintype.card I)
    (bad : ¬Function.Injective f) : Nonempty (Witness f) := by
  classical
  have coll : ∃ x y : I,x≠y ∧ f x=f y := by by_contra! ok;exact bad (fun x y eq => by by_contra ne;exact (ok x y ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  let R := univ.erase x
  have same : R.image f=univ.image f := by
    apply le_antisymm (image_subset_iff.mpr (fun i _ => mem_image_of_mem f (mem_univ i)))
    intro z hz;obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    by_cases eq : u=x
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq ▸ hit.symm⟩
    · exact mem_image.mpr ⟨u,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩
  have rc : R.card+1=Fintype.card I := by simpa [R] using card_erase_add_one (mem_univ x)
  have one := injOn_of_card_image_eq (show (R.image f).card=R.card by rw [same];omega)
  let E := univ.image f
  have ec : Eᶜ.card=1 := by rw [card_compl];change E.card+1=Fintype.card I at rank;omega
  obtain ⟨m,hm⟩ := card_eq_one.mp ec
  have em : E=univ.erase m := by
    ext z
    have a : z∈Eᶜ ↔ z=m := by rw [hm,mem_singleton]
    simpa using not_congr a
  refine ⟨⟨m,{x,y},card_pair ne,?_,?_,em⟩⟩
  · intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  · intro i j ij eq
    have inR (a b : I) (ax : a≠x) (bx : b≠x) (e : f a=f b) : a=b :=
      one (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨bx,mem_univ _⟩) e
    by_cases ix : i=x
    · subst i;have jy := inR j y ij.symm ne.symm (eq.symm.trans hit);simp [jy]
    by_cases jx : j=x
    · subst j;have iy := inR i y ij ne.symm (eq.trans hit);simp [iy]
    exact (ij (inR i j ix jx eq)).elim

theorem avoid (s g : I → I) (S : Witness s) (G : Witness g) (p : Equiv.Perm I)
    (out : p S.missed∉G.ker) : (univ.image (g ∘ p ∘ s)).card+2≤Fintype.card I := by
  classical
  let U := (univ.image s).image p
  have eq : U=univ.erase (p S.missed) := by
    dsimp [U]
    rw [S.range]
    ext z
    simp only [mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨i,hi,rfl⟩;exact fun h => hi (p.injective h)
    · intro h;exact ⟨p.symm z,fun eq => h (by rw [←eq, p.apply_symm_apply]),p.apply_symm_apply _⟩
  obtain ⟨x,y,ne,ke⟩ := card_eq_two.mp G.size
  have inside : G.ker⊆U := fun i hi => eq ▸ mem_erase.mpr ⟨fun e => out (e ▸ hi),mem_univ _⟩
  have hx : x∈G.ker := by simp [ke]
  have hy : y∈G.ker := by simp [ke]
  have strict : (U.image g).card<U.card := by
    have le : (U.image g).card≤U.card := card_image_le
    by_contra! bigger
    exact ne ((injOn_of_card_image_eq (le_antisymm le bigger)) (inside hx) (inside hy) (G.same x hx y hy))
  have cnt : U.card+1=Fintype.card I := by rw [eq];simpa using card_erase_add_one (mem_univ (p S.missed))
  change (univ.image (g ∘ p ∘ s)).card+2≤Fintype.card I
  have images : U.image g=univ.image (g ∘ p ∘ s) := by simp [U,image_image,Function.comp_def]
  rw [←images];omega

end DefectRow

/- A rank-defect-one map whose kernel and omitted point lie in a two-point
block splits into a collapse on that block and a permutation on its complement
as soon as one of the two kernel points remains in the block. -/
namespace GateBlockGeometry
open Finset DefectRow
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem block (s : I → I) (h : Witness s) (K : Finset I) (ker : h.ker=K)
    (miss : h.missed∈K) (retained : ∃ i∈K,s i∈K) :
    ∃ b∈K,(∀ i∈K,s i=b) ∧ Kᶜ.image s=Kᶜ := by
  classical
  obtain ⟨i,hi,hb⟩ := retained
  let b := s i
  have keep (x : I) (hx : x∈K) : s x=b := h.same x (ker ▸ hx) i (ker ▸ hi)
  have missed (x : I) : s x≠h.missed := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [h.range] at mem
    exact (mem_erase.mp mem).1
  have eq : ({b,h.missed}:Finset I)=K := eq_of_subset_of_card_le
    (by intro q hq;rcases mem_insert.mp hq with he|he;exact he ▸ hb;exact (mem_singleton.mp he) ▸ miss)
    (by rw [card_pair (missed i),←ker,h.size])
  refine ⟨b,hb,keep,?_⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply mem_compl.mpr
    intro inside
    have one : s x=b ∨ s x=h.missed := by simpa [←eq] using inside
    have hit := one.resolve_right (missed x)
    have xi : x≠i := fun h => (mem_compl.mp hx) (h ▸ hi)
    exact (mem_compl.mp hx) (ker ▸ (h.only x i xi hit).1)
  · intro y hy
    have neq : y≠h.missed := fun eq => (mem_compl.mp hy) (eq ▸ miss)
    have mem : y∈univ.image s := h.range ▸ mem_erase.mpr ⟨neq,mem_univ _⟩
    obtain ⟨x,_,sx⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨x,mem_compl.mpr (fun hx => (mem_compl.mp hy) (sx ▸ (keep x hx) ▸ hb)),sx⟩

theorem crosses_in (p : Equiv.Perm I) (K : Finset I) (cross : ¬∀ i,p i∈K ↔ i∈K) :
    ∃ a∈Kᶜ,p a∈K := by
  classical
  by_contra! none
  have inc : Kᶜ.image p⊆Kᶜ := image_subset_iff.mpr (fun x hx => mem_compl.mpr (none x hx))
  have eq : Kᶜ.image p=Kᶜ := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ p.injective])
  apply cross
  intro i
  constructor
  · intro h;by_contra out;exact none i (mem_compl.mpr out) h
  · intro hi;by_contra out
    have mem : p i∈Kᶜ.image p := by rw [eq];exact mem_compl.mpr out
    obtain ⟨x,hx,hit⟩ := mem_image.mp mem
    exact (mem_compl.mp hx) (p.injective hit ▸ hi)

theorem classify (s : I → I) (bad : ¬Function.Injective s) :
    (univ.image s).card+2≤Fintype.card I ∨ Nonempty (Witness s) := by
  classical
  by_cases low : (univ.image s).card+2≤Fintype.card I
  · exact Or.inl low
  apply Or.inr
  apply witness _ _ bad
  have cap := (univ.image s).card_le_univ
  have no : (univ.image s).card≠(univ : Finset I).card := by
    intro eq;exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  rw [card_univ] at no;omega

end GateBlockGeometry

/- A positive word exits a forbidden set of labels after no more moves
than the number of forbidden labels. -/
namespace PoolEscape
open Finset PoolRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {I : Type*} [Fintype I] [DecidableEq I]

def CanExit {α Q : Type*} (M : DFA α Q) (e : I → Q) (O : Finset I) (C : ℕ) : Prop :=
  ∀ i∈O,∀ K : Finset I,¬O⊆K → ∃ p : Equiv.Perm I,Row M e p (K.card*C) ∧ p i∉K

theorem ofReach {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set (Equiv.Perm I))
    (C : ℕ) (raw : ∀ g∈A,Row M e g C) (O : Finset I)
    (reach : ∀ i∈O,∀ j∈O,j∈MulAction.orbit (Subgroup.closure A) i) : CanExit M e O C := by
  classical
  intro i hi K out
  obtain ⟨j,hj,miss⟩ := not_subset.mp out
  obtain ⟨g,gj⟩ := reach i hi j hj
  change g.val i=j at gj
  obtain ⟨v,act⟩ := positive A i g
  obtain ⟨w,away,wl⟩ := short_exit (action A i) i K ⟨v,by rw [act,gj];exact miss⟩
  obtain ⟨p,equal,u,ul,ru⟩ := realize M e A C raw i w
  exact ⟨p,⟨u,ul.trans (Nat.mul_le_mul_right _ wl),ru⟩,(equal i) ▸ away⟩

end PoolEscape

/- When two deep pools nearly fill the table, their separate short return
orbits must already fill the same two blocks. The conclusion includes
original-alphabet navigation from any nonempty subset. -/
namespace TwoPoolPartition
open Finset PoolRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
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

end TwoPoolPartition

/- Locate a crossing row and rule out two simultaneous first exits when
only enough physical states for two single-depth pools are available. -/
namespace PhysicalCut
open Finset PoolRows TwoPoolPartition
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem castRow {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I)
    (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q)) (w : List α) (k : ℕ) (wl : w.length≤k) :
    Row M e (row M e c w) (k+t.length) := by
  exact ⟨w++t,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];rfl⟩

theorem outside {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I)
    (on : O.Nonempty) (op : O≠univ) : ∃ w : List α,w.length≤Fintype.card Q-O.card ∧
      ∃ i∈O,row M e c w i∉O := by
  classical
  by_contra! all
  obtain ⟨i,noti⟩ : ∃ i,i∉O := by by_contra! every;exact op (eq_univ_of_forall every)
  obtain ⟨q,eq⟩ := onto i
  have prop : pool c O≠univ := fun h => noti (eq ▸ (mem_filter.mp (show q∈pool c O from h ▸ mem_univ _)).2)
  have h := short_ball M reach (O.image e) (pool c O) (on.image _) prop (Fintype.card Q-O.card) (by
    intro x hx w wl;obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,all w wl j hj⟩)
  rw [card_image_of_injective _ ei] at h
  have sm := card_lt_card (ssubset_of_subset_of_ne (subset_univ _) prop)
  rw [card_univ] at sm;omega

theorem cross {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I)
    (on : O.Nonempty) (cn : Oᶜ.Nonempty) (j : ℕ) (cap : Fintype.card Q<Fintype.card I+2*j) :
    ∃ w : List α,w.length≤j ∧ ¬∀ i,row M e c w i∈O ↔ i∈O := by
  classical
  by_contra! all
  have op : O≠univ := by obtain ⟨x,h⟩ := cn;intro eq;exact (mem_compl.mp h) (eq ▸ mem_univ _)
  have cp : Oᶜ≠univ := by obtain ⟨x,h⟩ := on;intro eq;exact (mem_compl.mp (show x∈Oᶜ from eq ▸ mem_univ _)) h
  have keep : Invar M e c j O := all
  have vert := grow M reach e c ei onto O on op j keep
  have comp := grow M reach e c ei onto Oᶜ cn cp j (by intro w wl x;simp [keep w wl x])
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext i;simp [pool]
  rw [eq,card_compl,card_compl] at comp
  have co := O.card_le_univ;have cq := (pool c O).card_le_univ
  omega

theorem retains {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I) (cn : Oᶜ.Nonempty)
    (k m : ℕ) (km : k≤ m) (keep : Invar M e c m O) (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w))
    (cap : Fintype.card Q<Fintype.card I+3*k) (two : O.card=2) (w : List α) (wl : w.length≤ m+1) :
    ∃ i∈O,row M e c w i∈O := by
  classical
  have on : O.Nonempty := card_pos.mp (by omega)
  by_cases early : w.length≤ m
  · obtain ⟨i,hi⟩ := on;exact ⟨i,hi,(keep w early i).mpr hi⟩
  by_contra! leaves
  have high := CrossLayerWitness.pay M e c ei O O (by rfl) k m km (fun u ul i hi => (keep u ul i).mpr hi)
    faith w (by omega) leaves
  change O.card+k*O.card≤(pool c O).card at high
  rw [two] at high
  have cp : Oᶜ≠univ := by obtain ⟨x,h⟩ := on;intro eq;exact (mem_compl.mp (show x∈Oᶜ from eq ▸ mem_univ _)) h
  have comp := grow M reach e c ei onto Oᶜ cn cp m (by intro v vl x;simp [keep v vl x])
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext i;simp [pool]
  rw [eq,card_compl,card_compl,two] at comp
  have co := O.card_le_univ;have cq := (pool c O).card_le_univ
  omega

end PhysicalCut

/- Compose rank-dependent physical rows on one chosen route. A rank skipped
by a gate is charged zero. -/
namespace RouteIteration
open Finset PoolRows

def bank (price : ℕ → ℕ) (n : ℕ) := ∑ j∈range n,if j=0 then 0 else price (j+1)

theorem mono (p : ℕ → ℕ) {i j : ℕ} (ij : i≤j) : bank p i≤bank p j :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr ij) (by intros;omega)

theorem run {α Q I : Type*} [DecidableEq I] (M : DFA α Q) (e : I → Q)
    (good : Finset I → Prop) (price : ℕ → ℕ)
    (step : ∀ X,good X → 2≤X.card → ∃ f : I → I,Row M e f (price X.card) ∧
      (X.image f).card<X.card ∧ good (X.image f)) (X : Finset I) (hx : good X) :
    ∃ f : I → I,Row M e f (bank price X.card) ∧ (X.image f).card≤1 := by
  classical
  have loop (n : ℕ) : ∀ T : Finset I,T.card=n → good T →
      ∃ f : I → I,Row M e f (bank price n) ∧ (T.image f).card≤1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T tc tg
      by_cases low : n≤1
      · exact ⟨id,⟨[],by simp,fun _ => rfl⟩,by simpa [tc] using low⟩
      obtain ⟨f,raw,sm,keep⟩ := step T tg (by omega)
      obtain ⟨g,done,one⟩ := ih (T.image f).card (by omega) (T.image f) rfl keep
      obtain ⟨w,wl,act⟩ := comp raw done
      have sz := mono price (show (T.image f).card≤n-1 by omega)
      have eq : bank price n=bank price (n-1)+price n := by
        rcases n with _|m
        · omega
        · have ne : m≠0 := by omega
          simp [bank,sum_range_succ,ne]
      exact ⟨g ∘ f,⟨w,by rw [tc] at wl;rw [eq];omega,act⟩,by simpa [image_image] using one⟩
  exact loop X.card X rfl hx

end RouteIteration

/- One omitted label fixed by the cheap permutations. Route one survivor
through the omitted label and a second through the other kernel point. -/
namespace SinglePointPool
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

def price (d A Z F k : ℕ) := (d-k)*A+Z+(d-(k-1))*A+F

theorem drop {α Q : Type*} (M : DFA α Q) (e : I → Q) (m y a : I)
    (h z : I → I) (A Z F : ℕ) (hr : Row M e h F) (zr : Row M e z Z)
    (ym : y≠m) (am : a≠m) (merge : h m=h y) (miss : ∀ x,h x≠m) (exit : z a=m)
    (nav : Nav M e (univ.erase m) A) (X : Finset I) (sub : X⊆univ.erase m) (k : 2≤X.card) :
    ∃ f : I → I,Row M e f (price (univ.erase m).card A Z F X.card) ∧
      (X.image f).card<X.card ∧ X.image f⊆univ.erase m := by
  classical
  let D := univ.erase m
  have non : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,rp,_,ap⟩ := nav X non sub a (mem_erase.mpr ⟨am,mem_univ _⟩)
  let Y := (X.image p).image z
  have ymY : m∈Y := exit ▸ mem_image_of_mem z ap
  have cardY : Y.card≤X.card := card_image_le.trans card_image_le
  have ends (U : Finset I) : U.image h⊆D := by
    intro q hq;obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_erase.mpr ⟨miss i,mem_univ _⟩
  by_cases low : Y.card<X.card
  · obtain ⟨w,wl,act⟩ := comp (comp rp zr) hr
    refine ⟨h ∘ z ∘ p,⟨w,by unfold price;omega,act⟩,?_,?_⟩
    · simpa [Y,image_image,Function.comp_def] using (card_image_le (f:=h) (s:=Y)).trans_lt low
    · simpa [Y,image_image,Function.comp_def] using ends Y
  let U := Y.erase m
  have uc : U.card=X.card-1 := by rw [show U.card=Y.card-1 from card_erase_of_mem ymY];omega
  have un : U.Nonempty := card_pos.mp (by omega)
  have ud : U⊆D := fun i hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
  obtain ⟨q,rq,keep,hy⟩ := nav U un ud y (mem_erase.mpr ⟨ym,mem_univ _⟩)
  have qm : q m=m := by
    by_contra ne
    exact notMem_erase m univ ((keep m).mp (mem_erase.mpr ⟨ne,mem_univ _⟩))
  let V := Y.image q
  have vm : m∈V := qm ▸ mem_image_of_mem q ymY
  have vy : y∈V := image_subset_image (erase_subset m Y) hy
  have sm : (V.image h).card<V.card := by
    by_contra! ge
    exact ym ((injOn_of_card_image_eq (le_antisymm card_image_le ge)) vy vm merge.symm)
  have eq : V.card=Y.card := card_image_of_injective _ q.injective
  obtain ⟨w,wl,act⟩ := comp (comp (comp rp zr) rq) hr
  refine ⟨h ∘ q ∘ z ∘ p,⟨w,by simpa [price,uc] using wl,act⟩,?_,?_⟩
  · simpa [V,Y,image_image,Function.comp_def] using sm.trans_le (eq ▸ cardY)
  · simpa [V,Y,image_image,Function.comp_def] using ends V

theorem reset {α Q : Type*} (M : DFA α Q) (e : I → Q) (m y a : I)
    (h z : I → I) (A Z F : ℕ) (hr : Row M e h F) (zr : Row M e z Z)
    (ym : y≠m) (am : a≠m) (merge : h m=h y) (miss : ∀ x,h x≠m) (exit : z a=m)
    (nav : Nav M e (univ.erase m) A) :
    ∃ g : I → I,Row M e g (RouteIteration.bank (price (univ.erase m).card A Z F) (univ.erase m).card) ∧
      ((univ.erase m).image g).card≤1 :=
  RouteIteration.run M e (fun X => X⊆univ.erase m) _
    (fun X sub k => drop M e m y a h z A Z F hr zr ym am merge miss exit nav X sub k) _ (by rfl)

end SinglePointPool

/- A two-state kernel orbit and its complement. Each step kills one
survivor from the complement while retaining the same kernel representative. -/
namespace DoublePointPool
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

def price (d A F k : ℕ) := (d-(k-1))*A+F+A+F+F

theorem reset {α Q : Type*} (M : DFA α Q) (e : I → Q) (K : Finset I) (kc : K.card=2)
    (c b a : I) (cK : c∈K) (bK : b∈K) (aD : a∈Kᶜ) (h z : I → I) (A F : ℕ)
    (hr : Row M e h F) (zr : Row M e z F) (collapse : ∀ i∈K,h i=c)
    (perm : Kᶜ.image h=Kᶜ) (zb : z b∈K) (za : z a∈K)
    (navK : Nav M e K A) (navD : Nav M e Kᶜ A) :
    ∃ g : I → I,Row M e g (RouteIteration.bank (price Kᶜ.card A F) (insert c Kᶜ).card) ∧
      ((insert c Kᶜ).image g).card≤1 := by
  classical
  let D := Kᶜ
  have dc : c∉D := fun x => (mem_compl.mp x) cK
  have one : ({c}:Finset I)⊆K := singleton_subset_iff.mpr cK
  obtain ⟨tau,rt,kt,hb⟩ := navK {c} (singleton_nonempty c) one b bK
  have tb : tau c=b := by simpa [eq_comm] using hb
  have rt' : Row M e tau A := by simpa [kc] using rt
  have back : tau.symm a∈D := by
    apply mem_compl.mpr
    intro hk
    exact (mem_compl.mp aD) (by simpa using (kt _).mpr hk)
  have member : tau.symm a∈D.image h := perm ▸ back
  obtain ⟨a0,za0,ha0⟩ := mem_image.mp member
  have target : tau (h a0)=a := by rw [ha0,tau.apply_symm_apply]
  let Good (X : Finset I) := c∈X ∧ X⊆insert c D
  have step (X : Finset I) (ok : Good X) (k : 2≤X.card) :
      ∃ f : I → I,Row M e f (price D.card A F X.card) ∧ (X.image f).card<X.card ∧ Good (X.image f) := by
    let U := X.erase c
    have uc : U.card=X.card-1 := card_erase_of_mem ok.1
    have non : U.Nonempty := card_pos.mp (by omega)
    have sub : U⊆D := by
      intro i hi
      exact (mem_insert.mp (ok.2 (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    obtain ⟨p,rp,kp,hit⟩ := navD U non sub a0 za0
    obtain ⟨i,iu,pi⟩ := mem_image.mp hit
    let f := h ∘ z ∘ tau ∘ h ∘ p
    have pc : p c∈K := by by_contra ne;exact dc ((kp c).mp (mem_compl.mpr ne))
    have fc : f c=c := by simp [f,collapse _ pc,tb,collapse _ zb]
    have fi : f i=c := by simp [f,pi,target,collapse _ za]
    obtain ⟨w,wl,act⟩ := comp (comp (comp (comp rp hr) rt') zr) hr
    have ends (x : I) : h x∈insert c D := by
      by_cases hx : x∈K
      · simp [collapse _ hx]
      · apply mem_insert_of_mem
        change h x∈Kᶜ
        rw [←perm]
        exact mem_image_of_mem h (mem_compl.mpr hx)
    refine ⟨f,⟨w,by simpa [price,uc] using wl,act⟩,?_,?_,?_⟩
    · by_contra! ge
      exact (mem_erase.mp iu).1 ((injOn_of_card_image_eq (le_antisymm card_image_le ge)) (mem_erase.mp iu).2 ok.1 (fi.trans fc.symm))
    · exact fc ▸ mem_image_of_mem f ok.1
    · intro y hy;obtain ⟨x,_,rfl⟩ := mem_image.mp hy;exact ends _
  exact RouteIteration.run M e Good _ step _ ⟨mem_insert_self _ _,by rfl⟩

end DoublePointPool

/- Physical-word accounting at a two-block first singular return. -/
namespace BoundaryOutput
open Finset PoolRows DefectRow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {I : Type*} [Fintype I] [DecidableEq I]

def Result {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (L r A F Z : ℕ) : Prop :=
  (∃ w : List α,(univ.image (fun q => M.evalFrom q w)).card+2≤r ∧ w.length≤L+2*F+2*A) ∨
  (∃ w : List α,M.IsSynchronizingWord w ∧
    (w.length≤L+F+RouteIteration.bank (SinglePointPool.price (r-1) A Z F) (r-1) ∨
     w.length≤L+F+RouteIteration.bank (DoublePointPool.price (r-2) A F) (r-1)))

theorem enter {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (f : I → I) (F : ℕ) (fr : Row M e f F) : ∃ w : List α,
    (univ.image (fun q => M.evalFrom q w)).card≤(univ.image f).card ∧ w.length≤t.length+F := by
  classical
  obtain ⟨u,ul,act⟩ := fr
  have sub : univ.image (fun q => M.evalFrom q (t++u))⊆(univ.image f).image e := by
    intro q hq;obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨f (c x),mem_image_of_mem _ (mem_univ _),?_⟩
    rw [DFA.evalFrom_of_append,entry,act]
  exact ⟨t++u,(card_le_card sub).trans card_image_le,by simp;omega⟩

theorem quick {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s g : I → I) (S : Witness s) (G : Witness g) (A F Z : ℕ) (sr : Row M e s F) (gr : Row M e g F)
    (p : Equiv.Perm I) (pr : Row M e p (2*A)) (out : p S.missed∉G.ker) :
    Result M t.length (Fintype.card I) A F Z := by
  have drop := avoid s g S G p out
  obtain ⟨w,rank,wl⟩ := enter M e c t entry (g ∘ p ∘ s) _ (comp (comp sr pr) gr)
  exact Or.inl ⟨w,by omega,by omega⟩

theorem done {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s g : I → I) (F B : ℕ) (sr : Row M e s F) (gr : Row M e g B) (X : Finset I)
    (inside : univ.image s⊆X) (one : (X.image g).card≤1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤t.length+F+B := by
  obtain ⟨w,rank,wl⟩ := enter M e c t entry (g ∘ s) _ (comp sr gr)
  have use : univ.image (g ∘ s)⊆X.image g := by rw [←image_image];exact image_subset_image inside
  exact ⟨w,sync_of_one M (rank.trans ((card_le_card use).trans one)),by omega⟩

end BoundaryOutput

/- Handle a fixed missing label at the small block of a first singular row. -/
namespace SignedSingleton
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s : I → I) (S : Witness s) (A F : ℕ) (sr : Row M e s F) (mK : S.missed∈S.ker)
    (non : (univ.erase S.missed).Nonempty) (nav : Nav M e (univ.erase S.missed) A) :
    Result M t.length (Fintype.card I) A F (Fintype.card Q-(Fintype.card I-1)+t.length) := by
  classical
  let m := S.missed
  let D := univ.erase m
  have dc : D.card=Fintype.card I-1 := by simp [D]
  have dp : D≠univ := by intro eq;have h : m∈D := eq ▸ mem_univ _;exact notMem_erase _ _ h
  obtain ⟨w,wl,a,ha,exit⟩ := PhysicalCut.outside M reach e c ei onto D non dp
  let z := row M e c w
  have za : z a=m := by by_contra ne;exact exit (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have zr := PhysicalCut.castRow M e c t entry w (Fintype.card Q-D.card) wl
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have pick : ∃ y∈S.ker,y≠m := by
    by_cases eq : x=m
    · exact ⟨y,by simp [ker],eq ▸ xy.symm⟩
    · exact ⟨x,by simp [ker],eq⟩
  obtain ⟨y,yk,ym⟩ := pick
  have miss (x : I) : s x≠m := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [S.range] at mem;exact (mem_erase.mp mem).1
  obtain ⟨g,rg,one⟩ := SinglePointPool.reset M e m y a s z A (Fintype.card Q-D.card+t.length) F sr zr ym (mem_erase.mp ha).1
    (S.same _ mK _ yk) miss za nav
  obtain ⟨v,sync,b⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg D (S.range.le) one
  refine Or.inr ⟨v,sync,Or.inl ?_⟩
  change v.length≤t.length+F+RouteIteration.bank (SinglePointPool.price D.card A (Fintype.card Q-D.card+t.length) F) D.card at b
  simpa only [dc] using b

end SignedSingleton

/- The two-label trapped orbit. A crossing singular row gives an immediate
second drop. A crossing permutation brings an outside survivor to the kernel
alongside the designated inside one. -/
namespace SignedDouble
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition PoolEscape
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s z : I → I) (S : Witness s) (O : Finset I) (ker : S.ker=O) (mO : S.missed∈O)
    (A F Z : ℕ) (sr : Row M e s F) (zr : Row M e z F)
    (nav : Nav M e O A) (other : Nav M e Oᶜ A) (esc : CanExit M e O A)
    (stayS : ∃ i∈O,s i∈O) (stayZ : ∃ i∈O,z i∈O) (cross : ¬∀ i,z i∈O ↔ i∈O) :
    Result M t.length (Fintype.card I) A F Z := by
  classical
  have oc : O.card=2 := ker ▸ S.size
  obtain ⟨b,hb,coll,perm⟩ := GateBlockGeometry.block s S O ker mO stayS
  by_cases bij : Function.Injective z
  · let p := Equiv.ofBijective z (Finite.injective_iff_bijective.mp bij)
    obtain ⟨a,ha,za⟩ := GateBlockGeometry.crosses_in p O cross
    obtain ⟨j,hj,zj⟩ := stayZ
    obtain ⟨g,rg,one⟩ := DoublePointPool.reset M e O oc b j a hb hj ha s z A F sr zr coll perm zj za nav other
    have inside : univ.image s⊆insert b Oᶜ := by
      intro q hq;obtain ⟨x,_,rfl⟩ := mem_image.mp hq
      by_cases hx : x∈O
      · simp [coll _ hx]
      · apply mem_insert_of_mem;rw [←perm];exact mem_image_of_mem s (mem_compl.mpr hx)
    obtain ⟨v,sync,bl⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg _ inside one
    refine Or.inr ⟨v,sync,Or.inr ?_⟩
    have cs : Oᶜ.card=Fintype.card I-2 := by rw [card_compl,oc]
    have pop : 2≤Fintype.card I := oc ▸ O.card_le_univ
    have is : (insert b Oᶜ).card=Fintype.card I-1 := by rw [card_insert_of_notMem (by simpa using hb),cs];omega
    simpa only [cs,is] using bl
  rcases GateBlockGeometry.classify z bij with low|cert
  · obtain ⟨v,rr,vl⟩ := BoundaryOutput.enter M e c t entry z F zr
    exact Or.inl ⟨v,by omega,by omega⟩
  let G := Classical.choice cert
  by_cases inc : O⊆G.ker
  swap
  · obtain ⟨p,rp,out⟩ := esc S.missed mO _ inc
    rw [G.size] at rp
    exact BoundaryOutput.quick M e c t entry s z S G A F Z sr zr p rp out
  have equal : G.ker=O := (eq_of_subset_of_card_le inc (by rw [G.size,oc])).symm
  by_cases gm : G.missed∈O
  swap
  · have idr : Row M e (1 : Equiv.Perm I) (2*A) := ⟨[],by simp,fun _ => rfl⟩
    exact BoundaryOutput.quick M e c t entry z s G S A F Z zr sr 1 idr (by simpa [ker] using gm)
  obtain ⟨j,hj,collapse,same⟩ := GateBlockGeometry.block z G O equal gm stayZ
  exact (cross (by
    intro i
    constructor
    · intro h;by_contra no
      have outside : z i∈Oᶜ := by rw [←same];exact mem_image_of_mem z (mem_compl.mpr no)
      exact (mem_compl.mp outside) h
    · intro hi;rw [collapse i hi];exact hj)).elim

end SignedDouble

/- First singularity at depth k+1 in two nearly full physical pools.
The original table either loses two ranks in one short prefix, or the
same missing block furnishes a complete priced reset word. -/
namespace SparseGate
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition PoolEscape
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem boundary {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (j k m : ℕ) (jk : j≤k) (km : k≤ m) (splitRoom : Fintype.card Q<Fintype.card I+2*k+j)
    (crossRoom : Fintype.card Q<Fintype.card I+2*(m+1)) (layerRoom : Fintype.card Q<Fintype.card I+3*k)
    (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w))
    (notFull : ¬∀ i : I,MulAction.orbit (Subgroup.closure (gen M e c k)) i=Set.univ)
    (v : List α) (vl : v.length≤k+1) (bad : ¬Function.Injective (row M e c v)) :
    Result M t.length (Fintype.card I) (j+t.length) (m+1+t.length) (Fintype.card Q-(Fintype.card I-1)+t.length) := by
  classical
  let A := j+t.length
  let F := m+1+t.length
  let Z := Fintype.card Q-(Fintype.card I-1)+t.length
  let s := row M e c v
  have sr := PhysicalCut.castRow M e c t entry v (m+1) (by omega)
  rcases GateBlockGeometry.classify s bad with low|cert
  · obtain ⟨w,rr,wl⟩ := BoundaryOutput.enter M e c t entry s F sr
    exact Or.inl ⟨w,by omega,by dsimp [F] at wl;omega⟩
  let S := Classical.choice cert
  obtain ⟨B,bn,cn,inv,nb,nc⟩ := TwoPoolPartition.partition M reach e c ei onto t entry j k jk splitRoom faith notFull
  have derive (O : Finset I) (mO : S.missed∈O) (on : O.Nonempty) (dn : Oᶜ.Nonempty) (oi : Invar M e c k O)
      (nav : Nav M e O A) (esc : CanExit M e O A) (other : Nav M e Oᶜ A) : Result M t.length (Fintype.card I) A F Z := by
    by_cases inc : O⊆S.ker
    swap
    · obtain ⟨p,rp,out⟩ := esc S.missed mO _ inc
      rw [S.size] at rp
      exact BoundaryOutput.quick M e c t entry s s S S A F Z sr sr p rp out
    have oc := card_le_card inc
    rw [S.size] at oc
    by_cases one : O.card=1
    · obtain ⟨x,equal⟩ := card_eq_one.mp one
      have mx : S.missed=x := mem_singleton.mp (equal ▸ mO)
      have ed : Oᶜ=univ.erase S.missed := by ext z;simp [equal,mx]
      rw [ed] at dn other
      exact SignedSingleton.resolve M reach e c ei onto t entry s S A F sr (inc mO) dn other
    have two : O.card=2 := by have pos := on.card_pos;omega
    have ker : S.ker=O := (eq_of_subset_of_card_le inc (by rw [two,S.size])).symm
    obtain ⟨w0,wl0,cross0⟩ := PhysicalCut.cross M reach e c ei onto O on dn (m+1) crossRoom
    let P (d : ℕ) := ∃ w : List α,w.length≤d ∧ ¬∀ i,row M e c w i∈O ↔ i∈O
    have yes : ∃ d,P d := ⟨m+1,w0,wl0,cross0⟩
    let d := Nat.find yes
    have db : d≤ m+1 := Nat.find_min' yes ⟨w0,wl0,cross0⟩
    obtain ⟨w,wl,cross⟩ := (show P d from Nat.find_spec yes)
    have kd : k<d := by by_contra! small;exact cross (oi w (wl.trans small))
    have keep : Invar M e c (d-1) O := by
      intro x xl
      by_contra badx
      exact Nat.find_min yes (show d-1<d by omega) ⟨x,xl,badx⟩
    have zw := PhysicalCut.castRow M e c t entry w (m+1) (by omega)
    have stay := PhysicalCut.retains M reach e c ei onto O dn k (d-1) (by omega) keep faith layerRoom two
    exact SignedDouble.resolve M e c t entry s (row M e c w) S O ker mO A F Z sr zw nav other esc
      (stay v (by omega)) (stay w (by omega)) cross
  by_cases inB : S.missed∈B
  · exact derive B inB bn cn inv nb.1 nb.2 nc.1
  · have cd : Invar M e c k Bᶜ := by intro w wl x;simp [inv w wl x]
    exact derive Bᶜ (mem_compl.mpr inB) cn (by simpa using bn) cd nc.1 nc.2 (by simpa using nb.1)

end SparseGate

/- If the deep return menu admits a cut and its two physical pools nearly
exhaust the table, each deep cell is already a cell for the shorter menu. -/
namespace TwoPoolInheritance
open Finset SixReturnMotion PoolBalls WeightedBallGrowth AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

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
    simpa [row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega

theorem inherit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (inj : Function.Injective e) (onto : Function.Surjective c)
    (j m k : ℕ) (jm : j≤ m) (mk : m≤k) (cap : Fintype.card Q<6+2*m+j)
    (perm : ∀ s : List α,s.length≤k → Function.Injective (row M e c s))
    (notFull : ¬∀ x : I,MulAction.orbit (Subgroup.closure (generator M e c m)) x=Set.univ) :
    NoChain M e c j k := by
  classical
  push Not at notFull
  obtain ⟨i,proper⟩ := notFull
  let H := Subgroup.closure (generator M e c m)
  let O := (MulAction.orbit H i).toFinset
  have omem (z : I) : z∈O ↔ z∈MulAction.orbit H i := Set.mem_toFinset
  have oi : Invar M e c m O := by
    intro w wl x
    let f := row M e c w
    let b := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (perm w (wl.trans mk)))
    have bm : b∈generator M e c m := ⟨w,wl,fun _ => rfl⟩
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
  have sc := PoolBalls.grow M reach e c inj onto O on op m oi
  have st := PoolBalls.grow M reach e c inj onto Oᶜ cn cip m ci
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext z;simp [pool]
  have oc := O.card_le_univ
  have pc := (pool c O).card_le_univ
  simp only [Fintype.card_fin] at oc
  have cp := st
  rw [eq,card_compl,card_compl,Fintype.card_fin] at cp
  have cm : (pool c O).card<O.card+m+j := by omega
  have ccm : (pool c Oᶜ).card<Oᶜ.card+m+j := by rw [eq,card_compl,card_compl,Fintype.card_fin];omega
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
  intro X Y xn xy yp xs ys
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun x => xy.le (eq ▸ mem_univ x)))
  have xdiff := classify X xn xp (reflected M e c j k (jm.trans mk) perm X xs)
  have ydiff := classify Y (xn.mono xy.le) yp (reflected M e c j k (jm.trans mk) perm Y ys)
  obtain ⟨x,hx⟩ := xn
  have hY := xy.le hx
  rcases xdiff with a|a <;> rcases ydiff with b|b
  · exact xy.ne (a.trans b.symm)
  · exact (mem_compl.mp (b ▸ hY)) (a ▸ hx)
  · exact (mem_compl.mp (a ▸ hx)) (b ▸ hY)
  · exact xy.ne (a.trans b.symm)

end TwoPoolInheritance

/- The three-cell branch on 22 physical states. All word lengths are on
the original alphabet, with the true one-letter kernel reused for the tail. -/
namespace RankSixTwentyTwo
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem five_image {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
  let s (i : I) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤5 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset I).card := by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)

end RankSixTwentyTwo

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

/- Physical row distributions of real original words. -/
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

/- A late first nonpermutation forces at most two orbits in a cheaper menu. -/
namespace LateSix
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls

theorem noChain {α Q : Type*} [Fintype Q] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (onto : Function.Surjective c)
    (l k D : ℕ) (lk : l≤k) (kd : k≤D) (money : Fintype.card Q-6<D+l)
    (perm : ∀ v : List α,v.length≤D → Function.Injective (row M e c v))
    (late : ∃ u : List α,¬ Function.Injective (row M e c u)) :
    NoChain M e c l k := by
  classical
  intro X Y xn xy yp sx sy
  have xu:=PoolBalls.reflected M e c l k lk (fun w wl => perm w (wl.trans kd)) X sx
  have yu:=PoolBalls.reflected M e c l k lk (fun w wl => perm w (wl.trans kd)) Y sy
  let g : I → Fin 3 := fun i => if i∈X then 0 else if i∈Y then 1 else 2
  have sur : Function.Surjective g:=by
    obtain ⟨x,hx⟩:=xn
    obtain ⟨y,hyY,hyX⟩:=not_subset.mp xy.2
    obtain ⟨z,hz⟩ : ∃ z,z∉Y:=by by_contra! nh; exact yp (eq_univ_of_forall nh)
    intro b
    fin_cases b
    · exact ⟨x,by simp [g,hx]⟩
    · exact ⟨y,by simp [g,hyX,hyY]⟩
    · have nz : z∉X:=fun h => hz (xy.1 h)
      exact ⟨z,by simp [g,nz,hz]⟩
  have st (w : List α) (wl : w.length≤l) (i : I) : g (row M e c w i)=g i:=by
    simp [g,xu w wl i,yu w wl i]
  have b:=LateWindow.bound M e c g reach onto sur l D (lk.trans kd) perm late st
  simp only [Fintype.card_fin] at b
  omega

end LateSix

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
set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 6 → Q} {a b i j : Fin 6}
    (edge : Cheap M B (e a) (e b)) (matchEdge : SixPalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

theorem costs (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    PairIn M 5 (t.length+Fintype.card Q-4) ∧ PairIn M 4 (t.length+2*Fintype.card Q-6) ∧
    PairIn M 3 (2*t.length+3*Fintype.card Q-8) := by
  classical
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨e,ei,c,ec⟩ := label M [a] 6 hn rank.le
  obtain ⟨f,fi,d,fd⟩ := label M t 5 (by omega) r5
  have five : PairIn M 5 (t.length+Fintype.card Q-4) := by
    convert ChromaticFourTail.step M hs (k:=5) (by decide) f t d fd id 0
      (fun i j h => by change i=j at h;subst j;exact Cheap.refl _ _ _) using 1
    omega
  obtain ⟨p,cp⟩ := SixPalette.colorFour M e ei _ five
  have four : PairIn M 4 (t.length+2*Fintype.card Q-6) := by
    convert ChromaticFourTail.step M hs (k:=4) (by decide) e [a] c ec p _ cp using 1
    simp only [List.length_singleton];omega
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

theorem mixed (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+5*t.length+9*Fintype.card Q-23 := by
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨_,four,three⟩ := costs M hs a rank t r5
  obtain ⟨w,hw,b⟩ := finish M hs (by omega) z r4 _ _ four three
  exact ⟨w,hw,by omega⟩

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9*t.length+11*Fintype.card Q-31 := by
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨five,_,_⟩ := costs M hs a rank t r5
  obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
  have r4 : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
  obtain ⟨w,hw,b⟩ := mixed M hs a rank t r5 (t++u) r4
  exact ⟨w,hw,by rw [List.length_append] at b;omega⟩

end SixPrice

/- Hard-triangle coloring of the six-point return graph. -/
namespace SixPalette
open ChromaticFive Finset
abbrev I3 := Fin 3
abbrev I6 := Fin 6

set_option maxHeartbeats 4000000 in
private theorem assign (R : I3 → I3 → Prop) (A B C : Prop)
    (row : ∀ i,R i 0 ∨ R i 1 ∨ R i 2)
    (column : ∀ j,R 0 j ∨ R 1 j ∨ R 2 j)
    (pair : ∀ i j,i<j → ∀ l m : I3,l≠m →
      R i l ∨ R i m ∨ R j l ∨ R j m ∨ (if i=0 then if j=1 then A else B else C)) :
    ∃ x y z : I3,R 0 x ∧ R 1 y ∧ R 2 z ∧ (x=y → A) ∧ (x=z → B) ∧ (y=z → C) := by
  by_contra bad
  have miss (x y z : I3) := fun (h : R 0 x ∧ R 1 y ∧ R 2 z ∧ (x=y → A) ∧ (x=z → B) ∧ (y=z → C)) =>
    bad ⟨x,y,z,h⟩
  have r0 := row 0
  have c0 := column 0
  have r1 := row 1
  have c1 := column 1
  have r2 := row 2
  have c2 := column 2
  have p0101 := pair 0 1 (by decide) 0 1 (by decide)
  have p0102 := pair 0 1 (by decide) 0 2 (by decide)
  have p0112 := pair 0 1 (by decide) 1 2 (by decide)
  have p0201 := pair 0 2 (by decide) 0 1 (by decide)
  have p0202 := pair 0 2 (by decide) 0 2 (by decide)
  have p0212 := pair 0 2 (by decide) 1 2 (by decide)
  have p1201 := pair 1 2 (by decide) 0 1 (by decide)
  have p1202 := pair 1 2 (by decide) 0 2 (by decide)
  have p1212 := pair 1 2 (by decide) 1 2 (by decide)
  have m000 := miss 0 0 0
  have m001 := miss 0 0 1
  have m002 := miss 0 0 2
  have m010 := miss 0 1 0
  have m011 := miss 0 1 1
  have m012 := miss 0 1 2
  have m020 := miss 0 2 0
  have m021 := miss 0 2 1
  have m022 := miss 0 2 2
  have m100 := miss 1 0 0
  have m101 := miss 1 0 1
  have m102 := miss 1 0 2
  have m110 := miss 1 1 0
  have m111 := miss 1 1 1
  have m112 := miss 1 1 2
  have m120 := miss 1 2 0
  have m121 := miss 1 2 1
  have m122 := miss 1 2 2
  have m200 := miss 2 0 0
  have m201 := miss 2 0 1
  have m202 := miss 2 0 2
  have m210 := miss 2 1 0
  have m211 := miss 2 1 1
  have m212 := miss 2 1 2
  have m220 := miss 2 2 0
  have m221 := miss 2 2 1
  have m222 := miss 2 2 2
  clear row column pair miss bad
  simp only [show (0:I3) ≠ 1 by decide,show (0:I3) ≠ 2 by decide,show (1:I3) ≠ 2 by decide,
    show (1:I3) ≠ 0 by decide,show (2:I3) ≠ 0 by decide,show (2:I3) ≠ 1 by decide,
    ite_true,ite_false,true_implies,false_implies,and_true,true_and] at *
  grind (splits := 60) only

open ChromaticFive Finset

set_option maxHeartbeats 4000000 in
private theorem complete {m n : ℕ} (sum : m+n=6) (f : Fin m → I6) (fi : Function.Injective f) :
    ∃ g : Fin n → I6, ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i := by
  classical
  let T := (univ.image f)ᶜ
  have sz : T.card=n := by
    simp [T,card_compl,card_image_of_injective _ fi,I6]
    omega
  let a : T ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  refine ⟨fun j => (a.symm j).val,?_⟩
  intro i
  by_cases h : i ∈ univ.image f
  · obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact Or.inl ⟨j,eq⟩
  · exact Or.inr ⟨a ⟨i,mem_compl.mpr h⟩,by simp⟩

set_option maxHeartbeats 4000000 in
private theorem paste {m n : ℕ} (f : Fin m → I6) (g : Fin n → I6)
    (all : ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i)
    (R : I6 → I6 → Prop) (sym : ∀ {x y},R x y → R y x)
    (p : Fin m → I3) (q : Fin n → I3)
    (l : ∀ i j,p i=p j → R (f i) (f j))
    (r : ∀ i j,q i=q j → R (g i) (g j))
    (both : ∀ i j,q i=p j → R (g i) (f j)) :
    ∃ c : I6 → I3,∀ i j,c i=c j → R i j := by
  classical
  have paint (i : I6) : ∃ k,(∃ j,f j=i ∧ p j=k) ∨ ∃ j,g j=i ∧ q j=k := by
    rcases all i with ⟨j,e⟩|⟨j,e⟩
    · exact ⟨_,Or.inl ⟨j,e,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨j,e,rfl⟩⟩
  choose c col using paint
  refine ⟨c,?_⟩
  intro i j eq
  rcases col i with ⟨x,rfl,hx⟩|⟨x,rfl,hx⟩ <;> rcases col j with ⟨y,rfl,hy⟩|⟨y,rfl,hy⟩
  · exact l x y (hx.trans (eq.trans hy.symm))
  · exact sym (both y x (hy.trans (eq.symm.trans hx.symm)))
  · exact both x y (hx.trans (eq.trans hy.symm))
  · exact r x y (hx.trans (eq.trans hy.symm))

set_option maxHeartbeats 4000000 in
private theorem triples (R : I6 → I6 → Prop) (refl : ∀ i,R i i) (sym : ∀ {x y},R x y → R y x)
    (quad : ∀ i j k l,R i j ∨ R i k ∨ R i l ∨ R j k ∨ R j l ∨ R k l)
    (alive : ∀ x,∃ y,x≠y ∧ R x y)
    (f g : I3 → I6) (all : ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i)
    (hard : ∀ i j,R (f i) (f j) → i=j) :
    ∃ c : I6 → I3,∀ i j,c i=c j → R i j := by
  obtain ⟨x,y,z,rx,ry,rz,xy,xz,yz⟩ :=
    assign (fun i j => R (g i) (f j)) (R (g 0) (g 1)) (R (g 0) (g 2)) (R (g 1) (g 2))
      (by
        intro i
        rcases quad (g i) (f 0) (f 1) (f 2) with h|h|h|h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact ((by decide : (0:I3)≠1) (hard _ _ h)).elim
        · exact ((by decide : (0:I3)≠2) (hard _ _ h)).elim
        · exact ((by decide : (1:I3)≠2) (hard _ _ h)).elim)
      (by
        intro j
        obtain ⟨v,ne,r⟩ := alive (f j)
        rcases all v with ⟨k,rfl⟩|⟨k,rfl⟩
        · exact (ne (congrArg f (hard _ _ r))).elim
        · fin_cases k
          · exact .inl (sym r)
          · exact .inr (.inl (sym r))
          · exact .inr (.inr (sym r)))
      (by
        intro i j lt l m ne
        rcases quad (g i) (g j) (f l) (f m) with h|h|h|h|h|h
        · apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr
          fin_cases i <;> fin_cases j <;> first | exact h | contradiction
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact (ne (hard _ _ h)).elim)
  apply paste f g all R sym id ![x,y,z]
  · intro i j he
    change i=j at he
    subst j
    exact refl _
  · intro i j he
    fin_cases i <;> fin_cases j <;> first | exact refl _ | exact xy he | exact xz he | exact yz he | exact sym (xy he.symm) | exact sym (xz he.symm) | exact sym (yz he.symm)
  · intro i j he
    change ![x,y,z] i=j at he
    subst j
    fin_cases i
    · exact rx
    · exact ry
    · exact rz


set_option maxHeartbeats 4000000 in
private theorem noTriangle (R : I6 → I6 → Prop) (refl : ∀ i,R i i) (sym : ∀ {x y},R x y → R y x)
    (g : Fin 4 → I6) (simple : ∀ a b c,R a b ∨ R a c ∨ R b c) :
    ∃ p : Fin 4 → Fin 2,∀ i j,p i=p j → R (g i) (g j) := by
  classical
  let bit (i j : Fin 4) := decide (R (g i) (g j))
  let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
  have s (i j : Fin 4) : R (g i) (g j) ↔ R (g j) (g i) := ⟨sym,sym⟩
  have eqv (i j : Fin 4) : FourPalette.edge b i j=true ↔ R (g i) (g j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (refl _)
            | simpa [FourPalette.edge,b,bit] using s _ _
  have ok : FourPalette.noTri b := by
    intro i j k
    simpa only [eqv] using simple (g i) (g j) (g k)
  obtain ⟨p,hp⟩ := FourPalette.paint b ok
  exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

set_option maxHeartbeats 4000000 in
theorem colorThree {α Q : Type*} (M : DFA α Q) (e : I6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 4 B)
    (alive : ∀ x : I6,∃ y : I6,x≠y ∧ Cheap M B (e x) (e y)) :
    ∃ c : I6 → I3,∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let R (x y : I6) := Cheap M B (e x) (e y)
  have refl (x : I6) : R x x := Cheap.refl _ _ _
  have sym {x y : I6} (h : R x y) : R y x := Cheap.symm h
  have quad (a b c d : I6) : R a b ∨ R a c ∨ R a d ∨ R b c ∨ R b d ∨ R c d := by
    let t : Fin 4 → I6 := ![a,b,c,d]
    have yes : ∃ i j,i≠j ∧ R (t i) (t j) := by
      by_cases inj : Function.Injective t
      · exact hit _ (ei.comp inj)
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i,j,eq,ne⟩ := inj
        exact ⟨i,j,ne,by rw [eq];exact refl _⟩
    obtain ⟨i,j,ne,h⟩ := yes
    by_contra! bad
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := bad
    fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact ab h | exact ac h | exact ad h | exact bc h | exact bd h | exact cd h | exact ab (sym h) | exact ac (sym h) | exact ad (sym h) | exact bc (sym h) | exact bd (sym h) | exact cd (sym h)
  by_cases h : ∃ f : I3 → I6,∀ i j,R (f i) (f j) → i=j
  · obtain ⟨f,fr⟩ := h
    obtain ⟨g,all⟩ := complete (n:=3) (by decide) f (fun i j eq => fr i j (by rw [eq];exact refl _))
    exact triples R refl sym quad alive f g all fr
  have simple (a b c : I6) : R a b ∨ R a c ∨ R b c := by
    by_contra! bad
    obtain ⟨ab,ac,bc⟩ := bad
    apply h
    refine ⟨![a,b,c],?_⟩
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim | exact (ab (sym eq)).elim | exact (ac (sym eq)).elim | exact (bc (sym eq)).elim
  obtain ⟨y,ne,ok⟩ := alive 0
  let f : Fin 2 → I6 := ![0,y]
  have fi : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  obtain ⟨g,all⟩ := complete (n:=4) (by decide) f fi
  obtain ⟨q,rq⟩ := noTriangle R refl sym g simple
  apply paste f g all R sym (fun _ => 0) (fun i => (q i).succ)
  · intro i j _
    fin_cases i <;> fin_cases j <;> first | exact refl _ | exact ok | exact sym ok
  · exact fun i j h => rq i j (Fin.succ_injective _ h)
  · exact fun i j h => ((q i).succ_ne_zero h).elim

end SixPalette

namespace SixOdd
set_option maxHeartbeats 8000000 in
theorem full (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Prop)
    (h0 : q0 ∨ q1 ∨ q5)
    (h1 : q0 ∨ q2 ∨ q6)
    (h2 : q0 ∨ q3 ∨ q7)
    (h3 : q0 ∨ q4 ∨ q8)
    (h4 : q1 ∨ q2 ∨ q9)
    (h5 : q1 ∨ q3 ∨ q10)
    (h6 : q1 ∨ q4 ∨ q11)
    (h7 : q2 ∨ q3 ∨ q12)
    (h8 : q2 ∨ q4 ∨ q13)
    (h9 : q3 ∨ q4 ∨ q14)
    (h10 : q5 ∨ q6 ∨ q9)
    (h11 : q5 ∨ q7 ∨ q10)
    (h12 : q5 ∨ q8 ∨ q11)
    (h13 : q6 ∨ q7 ∨ q12)
    (h14 : q6 ∨ q8 ∨ q13)
    (h15 : q7 ∨ q8 ∨ q14)
    (h16 : q9 ∨ q10 ∨ q12)
    (h17 : q9 ∨ q11 ∨ q13)
    (h18 : q10 ∨ q11 ∨ q14)
    (h19 : q12 ∨ q13 ∨ q14)
    (h20 : q0 ∨ q5 ∨ q9 ∨ q12 ∨ q3)
    (h21 : q0 ∨ q5 ∨ q10 ∨ q12 ∨ q2)
    (h22 : q0 ∨ q6 ∨ q9 ∨ q10 ∨ q3)
    (h23 : q0 ∨ q6 ∨ q12 ∨ q10 ∨ q1)
    (h24 : q0 ∨ q7 ∨ q10 ∨ q9 ∨ q2)
    (h25 : q0 ∨ q7 ∨ q12 ∨ q9 ∨ q1)
    (h26 : q1 ∨ q5 ∨ q6 ∨ q12 ∨ q3)
    (h27 : q1 ∨ q5 ∨ q7 ∨ q12 ∨ q2)
    (h28 : q1 ∨ q9 ∨ q6 ∨ q7 ∨ q3)
    (h29 : q1 ∨ q10 ∨ q7 ∨ q6 ∨ q2)
    (h30 : q2 ∨ q6 ∨ q5 ∨ q10 ∨ q3)
    (h31 : q2 ∨ q9 ∨ q5 ∨ q7 ∨ q3)
    (h32 : q0 ∨ q5 ∨ q9 ∨ q13 ∨ q4)
    (h33 : q0 ∨ q5 ∨ q11 ∨ q13 ∨ q2)
    (h34 : q0 ∨ q6 ∨ q9 ∨ q11 ∨ q4)
    (h35 : q0 ∨ q6 ∨ q13 ∨ q11 ∨ q1)
    (h36 : q0 ∨ q8 ∨ q11 ∨ q9 ∨ q2)
    (h37 : q0 ∨ q8 ∨ q13 ∨ q9 ∨ q1)
    (h38 : q1 ∨ q5 ∨ q6 ∨ q13 ∨ q4)
    (h39 : q1 ∨ q5 ∨ q8 ∨ q13 ∨ q2)
    (h40 : q1 ∨ q9 ∨ q6 ∨ q8 ∨ q4)
    (h41 : q1 ∨ q11 ∨ q8 ∨ q6 ∨ q2)
    (h42 : q2 ∨ q6 ∨ q5 ∨ q11 ∨ q4)
    (h43 : q2 ∨ q9 ∨ q5 ∨ q8 ∨ q4)
    (h44 : q0 ∨ q5 ∨ q10 ∨ q14 ∨ q4)
    (h45 : q0 ∨ q5 ∨ q11 ∨ q14 ∨ q3)
    (h46 : q0 ∨ q7 ∨ q10 ∨ q11 ∨ q4)
    (h47 : q0 ∨ q7 ∨ q14 ∨ q11 ∨ q1)
    (h48 : q0 ∨ q8 ∨ q11 ∨ q10 ∨ q3)
    (h49 : q0 ∨ q8 ∨ q14 ∨ q10 ∨ q1)
    (h50 : q1 ∨ q5 ∨ q7 ∨ q14 ∨ q4)
    (h51 : q1 ∨ q5 ∨ q8 ∨ q14 ∨ q3)
    (h52 : q1 ∨ q10 ∨ q7 ∨ q8 ∨ q4)
    (h53 : q1 ∨ q11 ∨ q8 ∨ q7 ∨ q3)
    (h54 : q3 ∨ q7 ∨ q5 ∨ q11 ∨ q4)
    (h55 : q3 ∨ q10 ∨ q5 ∨ q8 ∨ q4)
    (h56 : q0 ∨ q6 ∨ q12 ∨ q14 ∨ q4)
    (h57 : q0 ∨ q6 ∨ q13 ∨ q14 ∨ q3)
    (h58 : q0 ∨ q7 ∨ q12 ∨ q13 ∨ q4)
    (h59 : q0 ∨ q7 ∨ q14 ∨ q13 ∨ q2)
    (h60 : q0 ∨ q8 ∨ q13 ∨ q12 ∨ q3)
    (h61 : q0 ∨ q8 ∨ q14 ∨ q12 ∨ q2)
    (h62 : q2 ∨ q6 ∨ q7 ∨ q14 ∨ q4)
    (h63 : q2 ∨ q6 ∨ q8 ∨ q14 ∨ q3)
    (h64 : q2 ∨ q12 ∨ q7 ∨ q8 ∨ q4)
    (h65 : q2 ∨ q13 ∨ q8 ∨ q7 ∨ q3)
    (h66 : q3 ∨ q7 ∨ q6 ∨ q13 ∨ q4)
    (h67 : q3 ∨ q12 ∨ q6 ∨ q8 ∨ q4)
    (h68 : q1 ∨ q9 ∨ q12 ∨ q14 ∨ q4)
    (h69 : q1 ∨ q9 ∨ q13 ∨ q14 ∨ q3)
    (h70 : q1 ∨ q10 ∨ q12 ∨ q13 ∨ q4)
    (h71 : q1 ∨ q10 ∨ q14 ∨ q13 ∨ q2)
    (h72 : q1 ∨ q11 ∨ q13 ∨ q12 ∨ q3)
    (h73 : q1 ∨ q11 ∨ q14 ∨ q12 ∨ q2)
    (h74 : q2 ∨ q9 ∨ q10 ∨ q14 ∨ q4)
    (h75 : q2 ∨ q9 ∨ q11 ∨ q14 ∨ q3)
    (h76 : q2 ∨ q12 ∨ q10 ∨ q11 ∨ q4)
    (h77 : q2 ∨ q13 ∨ q11 ∨ q10 ∨ q3)
    (h78 : q3 ∨ q10 ∨ q9 ∨ q13 ∨ q4)
    (h79 : q3 ∨ q12 ∨ q9 ∨ q11 ∨ q4)
    (h80 : q5 ∨ q9 ∨ q12 ∨ q14 ∨ q8)
    (h81 : q5 ∨ q9 ∨ q13 ∨ q14 ∨ q7)
    (h82 : q5 ∨ q10 ∨ q12 ∨ q13 ∨ q8)
    (h83 : q5 ∨ q10 ∨ q14 ∨ q13 ∨ q6)
    (h84 : q5 ∨ q11 ∨ q13 ∨ q12 ∨ q7)
    (h85 : q5 ∨ q11 ∨ q14 ∨ q12 ∨ q6)
    (h86 : q6 ∨ q9 ∨ q10 ∨ q14 ∨ q8)
    (h87 : q6 ∨ q9 ∨ q11 ∨ q14 ∨ q7)
    (h88 : q6 ∨ q12 ∨ q10 ∨ q11 ∨ q8)
    (h89 : q6 ∨ q13 ∨ q11 ∨ q10 ∨ q7)
    (h90 : q7 ∨ q10 ∨ q9 ∨ q13 ∨ q8)
    (h91 : q7 ∨ q12 ∨ q9 ∨ q11 ∨ q8)
    (h92 : ¬ (q5 ∧ q6 ∧ q7 ∧ q8 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h93 : ¬ (q1 ∧ q2 ∧ q3 ∧ q4 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h94 : ¬ (q0 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h95 : ¬ (q0 ∧ q2 ∧ q3 ∧ q4 ∧ q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h96 : ¬ (q1 ∧ q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h97 : ¬ (q2 ∧ q3 ∧ q4 ∧ q5 ∧ q12 ∧ q13 ∧ q14))
    (h98 : ¬ (q0 ∧ q1 ∧ q5 ∧ q12 ∧ q13 ∧ q14))
    (h99 : ¬ (q0 ∧ q1 ∧ q3 ∧ q4 ∧ q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h100 : ¬ (q2 ∧ q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h101 : ¬ (q1 ∧ q3 ∧ q4 ∧ q6 ∧ q10 ∧ q11 ∧ q14))
    (h102 : ¬ (q0 ∧ q2 ∧ q6 ∧ q10 ∧ q11 ∧ q14))
    (h103 : ¬ (q0 ∧ q3 ∧ q4 ∧ q7 ∧ q8 ∧ q9 ∧ q14))
    (h104 : ¬ (q1 ∧ q2 ∧ q7 ∧ q8 ∧ q9 ∧ q14))
    (h105 : ¬ (q3 ∧ q4 ∧ q5 ∧ q6 ∧ q9 ∧ q14))
    (h106 : ¬ (q0 ∧ q1 ∧ q2 ∧ q5 ∧ q6 ∧ q9 ∧ q14))
    (h107 : ¬ (q0 ∧ q1 ∧ q2 ∧ q4 ∧ q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h108 : ¬ (q3 ∧ q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h109 : ¬ (q1 ∧ q2 ∧ q4 ∧ q7 ∧ q9 ∧ q11 ∧ q13))
    (h110 : ¬ (q0 ∧ q3 ∧ q7 ∧ q9 ∧ q11 ∧ q13))
    (h111 : ¬ (q0 ∧ q2 ∧ q4 ∧ q6 ∧ q8 ∧ q10 ∧ q13))
    (h112 : ¬ (q1 ∧ q3 ∧ q6 ∧ q8 ∧ q10 ∧ q13))
    (h113 : ¬ (q2 ∧ q4 ∧ q5 ∧ q7 ∧ q10 ∧ q13))
    (h114 : ¬ (q0 ∧ q1 ∧ q3 ∧ q5 ∧ q7 ∧ q10 ∧ q13))
    (h115 : ¬ (q0 ∧ q1 ∧ q4 ∧ q5 ∧ q8 ∧ q11 ∧ q12))
    (h116 : ¬ (q2 ∧ q3 ∧ q5 ∧ q8 ∧ q11 ∧ q12))
    (h117 : ¬ (q1 ∧ q4 ∧ q6 ∧ q7 ∧ q11 ∧ q12))
    (h118 : ¬ (q0 ∧ q2 ∧ q3 ∧ q6 ∧ q7 ∧ q11 ∧ q12))
    (h119 : ¬ (q0 ∧ q4 ∧ q8 ∧ q9 ∧ q10 ∧ q12))
    (h120 : ¬ (q1 ∧ q2 ∧ q3 ∧ q8 ∧ q9 ∧ q10 ∧ q12))
    (h121 : ¬ (q4 ∧ q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12))
    (h122 : ¬ (q0 ∧ q1 ∧ q2 ∧ q3 ∧ q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12)) : False := by
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
theorem triple (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Prop)
    (h0 : q0 ∨ q1 ∨ q5)
    (h1 : q0 ∨ q2 ∨ q6)
    (h2 : q0 ∨ q3 ∨ q7)
    (h3 : q0 ∨ q4 ∨ q8)
    (h4 : q1 ∨ q2 ∨ q9)
    (h5 : q1 ∨ q3 ∨ q10)
    (h6 : q1 ∨ q4 ∨ q11)
    (h7 : q2 ∨ q3 ∨ q12)
    (h8 : q2 ∨ q4 ∨ q13)
    (h9 : q3 ∨ q4 ∨ q14)
    (h10 : q5 ∨ q6 ∨ q9)
    (h11 : q5 ∨ q7 ∨ q10)
    (h12 : q5 ∨ q8 ∨ q11)
    (h13 : q6 ∨ q7 ∨ q12)
    (h14 : q6 ∨ q8 ∨ q13)
    (h15 : q7 ∨ q8 ∨ q14)
    (h16 : q9 ∨ q10 ∨ q12)
    (h17 : q9 ∨ q11 ∨ q13)
    (h18 : q10 ∨ q11 ∨ q14)
    (h19 : q12 ∨ q13 ∨ q14)
    (h20 : ¬ (q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h21 : ¬ (q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h22 : ¬ (q5 ∧ q12 ∧ q13 ∧ q14))
    (h23 : ¬ (q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h24 : ¬ (q6 ∧ q10 ∧ q11 ∧ q14))
    (h25 : ¬ (q7 ∧ q8 ∧ q9 ∧ q14))
    (h26 : ¬ (q5 ∧ q6 ∧ q9 ∧ q14))
    (h27 : ¬ (q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h28 : ¬ (q7 ∧ q9 ∧ q11 ∧ q13))
    (h29 : ¬ (q6 ∧ q8 ∧ q10 ∧ q13))
    (h30 : ¬ (q5 ∧ q7 ∧ q10 ∧ q13))
    (h31 : ¬ (q5 ∧ q8 ∧ q11 ∧ q12))
    (h32 : ¬ (q6 ∧ q7 ∧ q11 ∧ q12))
    (h33 : ¬ (q8 ∧ q9 ∧ q10 ∧ q12))
    (h34 : ¬ (q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12))
    (h35 : ¬ (q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h36 : ¬ (q2 ∧ q3 ∧ q4 ∧ q12 ∧ q13 ∧ q14))
    (h37 : ¬ (q1 ∧ q12 ∧ q13 ∧ q14))
    (h38 : ¬ (q1 ∧ q3 ∧ q4 ∧ q10 ∧ q11 ∧ q14))
    (h39 : ¬ (q2 ∧ q10 ∧ q11 ∧ q14))
    (h40 : ¬ (q3 ∧ q4 ∧ q9 ∧ q14))
    (h41 : ¬ (q1 ∧ q2 ∧ q9 ∧ q14))
    (h42 : ¬ (q1 ∧ q2 ∧ q4 ∧ q9 ∧ q11 ∧ q13))
    (h43 : ¬ (q3 ∧ q9 ∧ q11 ∧ q13))
    (h44 : ¬ (q2 ∧ q4 ∧ q10 ∧ q13))
    (h45 : ¬ (q1 ∧ q3 ∧ q10 ∧ q13))
    (h46 : ¬ (q1 ∧ q4 ∧ q11 ∧ q12))
    (h47 : ¬ (q2 ∧ q3 ∧ q11 ∧ q12))
    (h48 : ¬ (q4 ∧ q9 ∧ q10 ∧ q12))
    (h49 : ¬ (q1 ∧ q2 ∧ q3 ∧ q9 ∧ q10 ∧ q12))
    (h50 : ¬ (q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h51 : ¬ (q2 ∧ q3 ∧ q4 ∧ q12 ∧ q13 ∧ q14))
    (h52 : ¬ (q0 ∧ q12 ∧ q13 ∧ q14))
    (h53 : ¬ (q0 ∧ q3 ∧ q4 ∧ q7 ∧ q8 ∧ q14))
    (h54 : ¬ (q2 ∧ q7 ∧ q8 ∧ q14))
    (h55 : ¬ (q3 ∧ q4 ∧ q6 ∧ q14))
    (h56 : ¬ (q0 ∧ q2 ∧ q6 ∧ q14))
    (h57 : ¬ (q0 ∧ q2 ∧ q4 ∧ q6 ∧ q8 ∧ q13))
    (h58 : ¬ (q3 ∧ q6 ∧ q8 ∧ q13))
    (h59 : ¬ (q2 ∧ q4 ∧ q7 ∧ q13))
    (h60 : ¬ (q0 ∧ q3 ∧ q7 ∧ q13))
    (h61 : ¬ (q0 ∧ q4 ∧ q8 ∧ q12))
    (h62 : ¬ (q2 ∧ q3 ∧ q8 ∧ q12))
    (h63 : ¬ (q4 ∧ q6 ∧ q7 ∧ q12))
    (h64 : ¬ (q0 ∧ q2 ∧ q3 ∧ q6 ∧ q7 ∧ q12)) : False := by
  grind (splits := 100) only

end SixOdd

/- Two more short moves turn a triangle-free obstruction on six labels
into a bipartite graph. Otherwise a five-cycle could be moved to at least
three distinct five-element subsets, impossible without a triangle. -/

namespace SixOdd
open Finset SixReturnMotion ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} (M : DFA α Q) (a : α)
  (e : SixReturnMotion.I→Q) (c : Q→SixReturnMotion.I)
  (k : ℕ) (entry : ∀ q,M.step q a=e (c q))
  (full : ∀ i : SixReturnMotion.I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)

def Travel (K : ℕ) (x y : SixReturnMotion.I) := ∃ (f : Perm) (w : List α),w.length≤K ∧ f x=y ∧
  ∀ i,M.evalFrom (e i) w=e (f i)

include entry full
theorem escape (x : SixReturnMotion.I) (D : Finset SixReturnMotion.I) (h : D.card<6) :
    ∃ y,y∉D ∧ Travel M e ((k+1)*D.card) x y := by
  classical
  obtain ⟨j,hj⟩ : ∃ j,j∉D := by
    by_contra! all
    have eq := eq_univ_of_forall all
    simp [eq,SixReturnMotion.I] at h
  let A := generator M e c k
  obtain ⟨g,hg⟩ : j∈MulAction.orbit (Subgroup.closure A) x := (full x) ▸ Set.mem_univ _
  change g.val x=j at hg
  obtain ⟨v,hv⟩ := positive A g
  obtain ⟨w,out,wl⟩ := short_exit (action A) x D ⟨v,by rw [hv,hg];exact hj⟩
  obtain ⟨f,hf⟩ := eval_perm A w
  obtain ⟨u,ul,hu⟩ := raw_word M a e c entry k w
  exact ⟨_,out,f,u,ul.trans (Nat.mul_le_mul_left (k+1) wl),(hf _).symm,fun i => by rw [hu,hf]⟩

theorem spread (x : SixReturnMotion.I) :
    ∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ Travel M e (2*(k+1)) x y ∧ Travel M e (2*(k+1)) x z := by
  obtain ⟨y,hy,p,u,ul,pu,eff⟩ := escape M a e c k entry full x {x} (by simp)
  have xy : x≠y := (show y≠x by simpa using hy).symm
  obtain ⟨z,hz,q,v,vl,qv,eff'⟩ := escape M a e c k entry full x {x,y} (by simp [xy])
  simp only [mem_insert,mem_singleton,not_or] at hz
  exact ⟨y,z,xy,Ne.symm hz.1,Ne.symm hz.2,⟨p,u,by simp at ul;omega,pu,eff⟩,
    ⟨q,v,by simp [xy] at vl;omega,qv,eff'⟩⟩

end SixOdd

namespace SixOdd
abbrev I := Fin 6
def Good (q : I→I→Prop) (m : ℕ) :=
  ∃ c : I→Fin 2,∀ i j,i.val≠m → j.val≠m → c i=c j → q i j

def denyPattern (q : I→I→Prop) (m : ℕ) (c : I→Fin 2) : Prop :=
  (if decide (0≠m ∧ 1≠m ∧ c 0=c 1)=true then q 0 1 else True) ∧
  (if decide (0≠m ∧ 2≠m ∧ c 0=c 2)=true then q 0 2 else True) ∧
  (if decide (0≠m ∧ 3≠m ∧ c 0=c 3)=true then q 0 3 else True) ∧
  (if decide (0≠m ∧ 4≠m ∧ c 0=c 4)=true then q 0 4 else True) ∧
  (if decide (0≠m ∧ 5≠m ∧ c 0=c 5)=true then q 0 5 else True) ∧
  (if decide (1≠m ∧ 2≠m ∧ c 1=c 2)=true then q 1 2 else True) ∧
  (if decide (1≠m ∧ 3≠m ∧ c 1=c 3)=true then q 1 3 else True) ∧
  (if decide (1≠m ∧ 4≠m ∧ c 1=c 4)=true then q 1 4 else True) ∧
  (if decide (1≠m ∧ 5≠m ∧ c 1=c 5)=true then q 1 5 else True) ∧
  (if decide (2≠m ∧ 3≠m ∧ c 2=c 3)=true then q 2 3 else True) ∧
  (if decide (2≠m ∧ 4≠m ∧ c 2=c 4)=true then q 2 4 else True) ∧
  (if decide (2≠m ∧ 5≠m ∧ c 2=c 5)=true then q 2 5 else True) ∧
  (if decide (3≠m ∧ 4≠m ∧ c 3=c 4)=true then q 3 4 else True) ∧
  (if decide (3≠m ∧ 5≠m ∧ c 3=c 5)=true then q 3 5 else True) ∧
  (if decide (4≠m ∧ 5≠m ∧ c 4=c 5)=true then q 4 5 else True)
set_option maxHeartbeats 2000000 in
theorem denied (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (m : ℕ) (bad : ¬Good q m) (c : I→Fin 2) : ¬denyPattern q m c := by
  intro h
  apply bad
  refine ⟨c,?_⟩
  have up (i j : I) (lt : i<j) (ni : i.val≠m) (nj : j.val≠m) (eq : c i=c j) : q i j := by
    rcases h with ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩
    have get {P : Prop} {b : Bool} (x : if b=true then P else True) (y : b=true) : P := by simpa [y] using x
    fin_cases i <;> fin_cases j
    · exact False.elim ((by decide : ¬(0:I)<0) lt)
    · exact get h01 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h02 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h03 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h04 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h05 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(1:I)<0) lt)
    · exact False.elim ((by decide : ¬(1:I)<1) lt)
    · exact get h12 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h13 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h14 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h15 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(2:I)<0) lt)
    · exact False.elim ((by decide : ¬(2:I)<1) lt)
    · exact False.elim ((by decide : ¬(2:I)<2) lt)
    · exact get h23 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h24 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h25 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(3:I)<0) lt)
    · exact False.elim ((by decide : ¬(3:I)<1) lt)
    · exact False.elim ((by decide : ¬(3:I)<2) lt)
    · exact False.elim ((by decide : ¬(3:I)<3) lt)
    · exact get h34 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h35 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(4:I)<0) lt)
    · exact False.elim ((by decide : ¬(4:I)<1) lt)
    · exact False.elim ((by decide : ¬(4:I)<2) lt)
    · exact False.elim ((by decide : ¬(4:I)<3) lt)
    · exact False.elim ((by decide : ¬(4:I)<4) lt)
    · exact get h45 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(5:I)<0) lt)
    · exact False.elim ((by decide : ¬(5:I)<1) lt)
    · exact False.elim ((by decide : ¬(5:I)<2) lt)
    · exact False.elim ((by decide : ¬(5:I)<3) lt)
    · exact False.elim ((by decide : ¬(5:I)<4) lt)
    · exact False.elim ((by decide : ¬(5:I)<5) lt)
  intro i j ni nj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact up i j lt ni nj eq
  · subst j;exact refl _
  · exact sym _ _ (up j i gt nj ni eq.symm)

def arc (q : I→I→Prop) (i j : I) := q (min i j) (max i j)
theorem parity (a b c d e : Fin 2) : a=b ∨ b=c ∨ c=d ∨ d=e ∨ e=a := by
  revert a b c d e;decide

set_option maxHeartbeats 8000000 in
theorem findHole (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (bad6 : ¬Good q 6) : ∃ m : I,¬Good q m.val := by
  by_contra! all
  have gap (m i j k l r : I) (out : i≠m ∧ j≠m ∧ k≠m ∧ l≠m ∧ r≠m) :
      arc q i j ∨ arc q j k ∨ arc q k l ∨ arc q l r ∨ arc q r i := by
    obtain ⟨c,h⟩ := all m
    have link (u v : I) (um : u≠m) (vm : v≠m) (e : c u=c v) : arc q u v := by
      have yes := h u v (fun z => um (Fin.ext z)) (fun z => vm (Fin.ext z)) e
      rcases le_total u v with le|le
      · simpa [arc,min_eq_left le,max_eq_right le] using yes
      · simpa [arc,min_eq_right le,max_eq_left le] using sym u v yes
    obtain ⟨a,b,d,f,g⟩ := out
    rcases parity (c i) (c j) (c k) (c l) (c r) with e|e|e|e|e
    · exact Or.inl (link _ _ a b e)
    · exact Or.inr (Or.inl (link _ _ b d e))
    · exact Or.inr (Or.inr (Or.inl (link _ _ d f e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (link _ _ f g e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (link _ _ g a e))))
  apply full (q 0 1) (q 0 2) (q 0 3) (q 0 4) (q 0 5) (q 1 2) (q 1 3) (q 1 4) (q 1 5) (q 2 3) (q 2 4) (q 2 5) (q 3 4) (q 3 5) (q 4 5)
  · exact tri 0 1 2
  · exact tri 0 1 3
  · exact tri 0 1 4
  · exact tri 0 1 5
  · exact tri 0 2 3
  · exact tri 0 2 4
  · exact tri 0 2 5
  · exact tri 0 3 4
  · exact tri 0 3 5
  · exact tri 0 4 5
  · exact tri 1 2 3
  · exact tri 1 2 4
  · exact tri 1 2 5
  · exact tri 1 3 4
  · exact tri 1 3 5
  · exact tri 1 4 5
  · exact tri 2 3 4
  · exact tri 2 3 5
  · exact tri 2 4 5
  · exact tri 3 4 5
  · exact gap 5 0 1 2 3 4 (by decide)
  · exact gap 5 0 1 2 4 3 (by decide)
  · exact gap 5 0 1 3 2 4 (by decide)
  · exact gap 5 0 1 3 4 2 (by decide)
  · exact gap 5 0 1 4 2 3 (by decide)
  · exact gap 5 0 1 4 3 2 (by decide)
  · exact gap 5 0 2 1 3 4 (by decide)
  · exact gap 5 0 2 1 4 3 (by decide)
  · exact gap 5 0 2 3 1 4 (by decide)
  · exact gap 5 0 2 4 1 3 (by decide)
  · exact gap 5 0 3 1 2 4 (by decide)
  · exact gap 5 0 3 2 1 4 (by decide)
  · exact gap 4 0 1 2 3 5 (by decide)
  · exact gap 4 0 1 2 5 3 (by decide)
  · exact gap 4 0 1 3 2 5 (by decide)
  · exact gap 4 0 1 3 5 2 (by decide)
  · exact gap 4 0 1 5 2 3 (by decide)
  · exact gap 4 0 1 5 3 2 (by decide)
  · exact gap 4 0 2 1 3 5 (by decide)
  · exact gap 4 0 2 1 5 3 (by decide)
  · exact gap 4 0 2 3 1 5 (by decide)
  · exact gap 4 0 2 5 1 3 (by decide)
  · exact gap 4 0 3 1 2 5 (by decide)
  · exact gap 4 0 3 2 1 5 (by decide)
  · exact gap 3 0 1 2 4 5 (by decide)
  · exact gap 3 0 1 2 5 4 (by decide)
  · exact gap 3 0 1 4 2 5 (by decide)
  · exact gap 3 0 1 4 5 2 (by decide)
  · exact gap 3 0 1 5 2 4 (by decide)
  · exact gap 3 0 1 5 4 2 (by decide)
  · exact gap 3 0 2 1 4 5 (by decide)
  · exact gap 3 0 2 1 5 4 (by decide)
  · exact gap 3 0 2 4 1 5 (by decide)
  · exact gap 3 0 2 5 1 4 (by decide)
  · exact gap 3 0 4 1 2 5 (by decide)
  · exact gap 3 0 4 2 1 5 (by decide)
  · exact gap 2 0 1 3 4 5 (by decide)
  · exact gap 2 0 1 3 5 4 (by decide)
  · exact gap 2 0 1 4 3 5 (by decide)
  · exact gap 2 0 1 4 5 3 (by decide)
  · exact gap 2 0 1 5 3 4 (by decide)
  · exact gap 2 0 1 5 4 3 (by decide)
  · exact gap 2 0 3 1 4 5 (by decide)
  · exact gap 2 0 3 1 5 4 (by decide)
  · exact gap 2 0 3 4 1 5 (by decide)
  · exact gap 2 0 3 5 1 4 (by decide)
  · exact gap 2 0 4 1 3 5 (by decide)
  · exact gap 2 0 4 3 1 5 (by decide)
  · exact gap 1 0 2 3 4 5 (by decide)
  · exact gap 1 0 2 3 5 4 (by decide)
  · exact gap 1 0 2 4 3 5 (by decide)
  · exact gap 1 0 2 4 5 3 (by decide)
  · exact gap 1 0 2 5 3 4 (by decide)
  · exact gap 1 0 2 5 4 3 (by decide)
  · exact gap 1 0 3 2 4 5 (by decide)
  · exact gap 1 0 3 2 5 4 (by decide)
  · exact gap 1 0 3 4 2 5 (by decide)
  · exact gap 1 0 3 5 2 4 (by decide)
  · exact gap 1 0 4 2 3 5 (by decide)
  · exact gap 1 0 4 3 2 5 (by decide)
  · exact gap 0 1 2 3 4 5 (by decide)
  · exact gap 0 1 2 3 5 4 (by decide)
  · exact gap 0 1 2 4 3 5 (by decide)
  · exact gap 0 1 2 4 5 3 (by decide)
  · exact gap 0 1 2 5 3 4 (by decide)
  · exact gap 0 1 2 5 4 3 (by decide)
  · exact gap 0 1 3 2 4 5 (by decide)
  · exact gap 0 1 3 2 5 4 (by decide)
  · exact gap 0 1 3 4 2 5 (by decide)
  · exact gap 0 1 3 5 2 4 (by decide)
  · exact gap 0 1 4 2 3 5 (by decide)
  · exact gap 0 1 4 3 2 5 (by decide)
  · rintro ⟨h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h1,h2,h3,h4,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,0,0,0,0] ⟨trivial,h1,h2,h3,h4,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h0,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,0,0,0,0] ⟨h0,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h0,h2,h3,h4,h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,1,0,0,0] ⟨h0,trivial,h2,h3,h4,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,1,0,0,0] ⟨trivial,h1,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h5,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,1,0,0,0] ⟨trivial,trivial,h2,h3,h4,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h1,h5,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,1,0,0,0] ⟨h0,h1,trivial,trivial,trivial,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h1,h3,h4,h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,0,1,0,0] ⟨h0,h1,trivial,h3,h4,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h2,h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h1,h3,h4,h6,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,0,1,0,0] ⟨trivial,h1,trivial,h3,h4,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h6,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,0,1,0,0] ⟨h0,trivial,h2,trivial,trivial,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h0,h3,h4,h7,h8,h9,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,1,1,0,0] ⟨h0,trivial,trivial,h3,h4,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h7,h8,h9,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,1,1,0,0] ⟨trivial,h1,h2,trivial,trivial,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h5,h6,h9,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,1,1,0,0] ⟨trivial,trivial,trivial,h3,h4,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h1,h2,h5,h6,h9,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,1,1,0,0] ⟨h0,h1,h2,trivial,trivial,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h1,h2,h4,h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![0,0,0,0,1,0] ⟨h0,h1,h2,trivial,h4,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h3,h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h1,h2,h4,h7,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![0,1,0,0,1,0] ⟨trivial,h1,h2,trivial,h4,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h0,h3,h7,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![1,1,0,0,1,0] ⟨h0,trivial,trivial,h3,trivial,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h0,h2,h4,h6,h8,h10,h13⟩
    exact denied q refl sym 6 bad6 ![0,0,1,0,1,0] ⟨h0,trivial,h2,trivial,h4,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h3,h6,h8,h10,h13⟩
    exact denied q refl sym 6 bad6 ![1,0,1,0,1,0] ⟨trivial,h1,trivial,h3,trivial,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h5,h7,h10,h13⟩
    exact denied q refl sym 6 bad6 ![0,1,1,0,1,0] ⟨trivial,trivial,h2,trivial,h4,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h1,h3,h5,h7,h10,h13⟩
    exact denied q refl sym 6 bad6 ![1,1,1,0,1,0] ⟨h0,h1,trivial,h3,trivial,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h1,h4,h5,h8,h11,h12⟩
    exact denied q refl sym 6 bad6 ![0,0,0,1,1,0] ⟨h0,h1,trivial,trivial,h4,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h5,h8,h11,h12⟩
    exact denied q refl sym 6 bad6 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h1,h4,h6,h7,h11,h12⟩
    exact denied q refl sym 6 bad6 ![0,1,0,1,1,0] ⟨trivial,h1,trivial,trivial,h4,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h0,h2,h3,h6,h7,h11,h12⟩
    exact denied q refl sym 6 bad6 ![1,1,0,1,1,0] ⟨h0,trivial,h2,h3,trivial,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h0,h4,h8,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![0,0,1,1,1,0] ⟨h0,trivial,trivial,trivial,h4,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h1,h2,h3,h8,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![1,0,1,1,1,0] ⟨trivial,h1,h2,h3,trivial,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h4,h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![0,1,1,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h0,h1,h2,h3,h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![1,1,1,1,1,0] ⟨h0,h1,h2,h3,trivial,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩

set_option maxHeartbeats 8000000 in
theorem noThree (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (bad0 : ¬Good q 0) (bad1 : ¬Good q 1)
    (bad2 : ¬Good q 2) : False := by
  apply triple (q 0 1) (q 0 2) (q 0 3) (q 0 4) (q 0 5) (q 1 2) (q 1 3) (q 1 4) (q 1 5) (q 2 3) (q 2 4) (q 2 5) (q 3 4) (q 3 5) (q 4 5)
  · exact tri 0 1 2
  · exact tri 0 1 3
  · exact tri 0 1 4
  · exact tri 0 1 5
  · exact tri 0 2 3
  · exact tri 0 2 4
  · exact tri 0 2 5
  · exact tri 0 3 4
  · exact tri 0 3 5
  · exact tri 0 4 5
  · exact tri 1 2 3
  · exact tri 1 2 4
  · exact tri 1 2 5
  · exact tri 1 3 4
  · exact tri 1 3 5
  · exact tri 1 4 5
  · exact tri 2 3 4
  · exact tri 2 3 5
  · exact tri 2 4 5
  · exact tri 3 4 5
  · rintro ⟨h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,1,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h5,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,1,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,0,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h6,h10,h11,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,0,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h7,h8,h9,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,1,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h5,h6,h9,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,1,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 0 bad0 ![0,0,0,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h7,h9,h11,h13⟩
    exact denied q refl sym 0 bad0 ![0,1,0,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h6,h8,h10,h13⟩
    exact denied q refl sym 0 bad0 ![0,0,1,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h5,h7,h10,h13⟩
    exact denied q refl sym 0 bad0 ![0,1,1,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h5,h8,h11,h12⟩
    exact denied q refl sym 0 bad0 ![0,0,0,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h6,h7,h11,h12⟩
    exact denied q refl sym 0 bad0 ![0,1,0,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h8,h9,h10,h12⟩
    exact denied q refl sym 0 bad0 ![0,0,1,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 0 bad0 ![0,1,1,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,1,0,0,0] ⟨trivial,trivial,h2,h3,h4,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,1,0,0,0] ⟨trivial,h1,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h3,h4,h10,h11,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,0,1,0,0] ⟨trivial,h1,trivial,h3,h4,trivial,trivial,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h2,h10,h11,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h9,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,1,1,0,0] ⟨trivial,trivial,trivial,h3,h4,trivial,trivial,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h9,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,1,1,0,0] ⟨trivial,h1,h2,trivial,trivial,trivial,trivial,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h4,h9,h11,h13⟩
    exact denied q refl sym 1 bad1 ![0,0,0,0,1,0] ⟨trivial,h1,h2,trivial,h4,trivial,trivial,trivial,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h3,h9,h11,h13⟩
    exact denied q refl sym 1 bad1 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,trivial,trivial,trivial,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h10,h13⟩
    exact denied q refl sym 1 bad1 ![0,0,1,0,1,0] ⟨trivial,trivial,h2,trivial,h4,trivial,trivial,trivial,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h3,h10,h13⟩
    exact denied q refl sym 1 bad1 ![1,0,1,0,1,0] ⟨trivial,h1,trivial,h3,trivial,trivial,trivial,trivial,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h4,h11,h12⟩
    exact denied q refl sym 1 bad1 ![0,0,0,1,1,0] ⟨trivial,h1,trivial,trivial,h4,trivial,trivial,trivial,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h11,h12⟩
    exact denied q refl sym 1 bad1 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h4,h9,h10,h12⟩
    exact denied q refl sym 1 bad1 ![0,0,1,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,trivial,trivial,trivial,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h1,h2,h3,h9,h10,h12⟩
    exact denied q refl sym 1 bad1 ![1,0,1,1,1,0] ⟨trivial,h1,h2,h3,trivial,trivial,trivial,trivial,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![0,1,0,0,0,0] ⟨trivial,trivial,h2,h3,h4,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![1,1,0,0,0,0] ⟨h0,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h3,h4,h7,h8,h14⟩
    exact denied q refl sym 2 bad2 ![0,0,0,1,0,0] ⟨h0,trivial,trivial,h3,h4,trivial,trivial,h7,h8,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h2,h7,h8,h14⟩
    exact denied q refl sym 2 bad2 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,trivial,trivial,h7,h8,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h6,h14⟩
    exact denied q refl sym 2 bad2 ![0,1,0,1,0,0] ⟨trivial,trivial,trivial,h3,h4,trivial,h6,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h6,h14⟩
    exact denied q refl sym 2 bad2 ![1,1,0,1,0,0] ⟨h0,trivial,h2,trivial,trivial,trivial,h6,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h4,h6,h8,h13⟩
    exact denied q refl sym 2 bad2 ![0,0,0,0,1,0] ⟨h0,trivial,h2,trivial,h4,trivial,h6,trivial,h8,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h3,h6,h8,h13⟩
    exact denied q refl sym 2 bad2 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,trivial,h6,trivial,h8,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h7,h13⟩
    exact denied q refl sym 2 bad2 ![0,1,0,0,1,0] ⟨trivial,trivial,h2,trivial,h4,trivial,trivial,h7,trivial,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h3,h7,h13⟩
    exact denied q refl sym 2 bad2 ![1,1,0,0,1,0] ⟨h0,trivial,trivial,h3,trivial,trivial,trivial,h7,trivial,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h4,h8,h12⟩
    exact denied q refl sym 2 bad2 ![0,0,0,1,1,0] ⟨h0,trivial,trivial,trivial,h4,trivial,trivial,trivial,h8,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h8,h12⟩
    exact denied q refl sym 2 bad2 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,trivial,trivial,trivial,h8,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h4,h6,h7,h12⟩
    exact denied q refl sym 2 bad2 ![0,1,0,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,trivial,h6,h7,trivial,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h0,h2,h3,h6,h7,h12⟩
    exact denied q refl sym 2 bad2 ![1,1,0,1,1,0] ⟨h0,trivial,h2,h3,trivial,trivial,h6,h7,trivial,trivial,trivial,trivial,h12,trivial,trivial⟩
end SixOdd

namespace SixOdd
open Finset ChromaticFive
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



theorem choose (x y z : I) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ f : Equiv.Perm I,f 0=x ∧ f 1=y ∧ f 2=z := by
  let p := Equiv.swap 0 x
  have px : p 0=x := Equiv.swap_apply_left _ _
  let q := (Equiv.swap 1 (p.symm y)).trans p
  have qx : q 0=x := by
    have out : (0:I)≠p.symm y := fun h => xy (by rw [←px,h,Equiv.apply_symm_apply])
    simp [q,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠1) out,px]
  have qy : q 1=y := by simp [q]
  let r := (Equiv.swap 2 (q.symm z)).trans q
  refine ⟨r,?_,?_,by simp [r]⟩
  · have out : (0:I)≠q.symm z := fun h => xz (by rw [←qx,h,Equiv.apply_symm_apply])
    simp [r,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠2) out,qx]
  · have out : (1:I)≠q.symm z := fun h => yz (by rw [←qy,h,Equiv.apply_symm_apply])
    simp [r,Equiv.swap_apply_of_ne_of_ne (by decide : (1:I)≠2) out,qy]

theorem cap (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (x y z : I) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (bx : ¬Good q x.val) (by' : ¬Good q y.val) (bz : ¬Good q z.val) : False := by
  obtain ⟨f,hx,hy,hz⟩ := choose x y z xy xz yz
  let r (i j : I) := q (f i) (f j)
  have lift (i : I) (h : ¬Good q (f i).val) : ¬Good r i.val := by
    rintro ⟨p,cp⟩
    apply h
    refine ⟨p ∘ f.symm,?_⟩
    intro a b ai bi eq
    have ne (d : I) (nd : d.val≠(f i).val) : (f.symm d).val ≠ i.val := by
      intro e
      have he := Fin.ext e
      exact nd (by rw [←he,Equiv.apply_symm_apply])
    have h' := cp (f.symm a) (f.symm b) (ne a ai) (ne b bi) eq
    simpa [r] using h'
  exact noThree r (fun i => refl (f i)) (fun i j => sym (f i) (f j))
    (fun i j k => tri (f i) (f j) (f k)) (lift 0 (by rwa [hx])) (lift 1 (by rwa [hy]))
    (lift 2 (by rwa [hz]))

theorem colorTwo (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (k : ℕ) (entry : ∀ q,M.step q a=e (c q))
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (SixReturnMotion.generator M e c k)) i=Set.univ)
    (B : ℕ) (hit : PairIn M 3 B) :
    ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (B+2*(k+1)) (e i) (e j) := by
  classical
  let q (K : ℕ) (i j : I) := Cheap M K (e i) (e j)
  have tri (i j k : I) : q B i j ∨ q B i k ∨ q B j k := everyThree M hit _ _ _
  have up {i j : I} (h : q B i j) : q (B+2*(k+1)) i j := by
    obtain ⟨w,wl,eff⟩ := h
    exact ⟨w,by omega,eff⟩
  have tri' (i j r : I) : q (B+2*(k+1)) i j ∨ q (B+2*(k+1)) i r ∨ q (B+2*(k+1)) j r :=
    (tri i j r).imp up (Or.imp up up)
  by_contra fail
  have bad : ¬Good (q (B+2*(k+1))) 6 := by
    rintro ⟨p,cp⟩
    exact fail ⟨p,fun i j => cp i j (by omega) (by omega)⟩
  obtain ⟨x,bx⟩ := findHole (q (B+2*(k+1))) (fun i => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri' bad
  obtain ⟨y,z,xy,xz,yz,g,h⟩ := spread M a e c k entry full x
  have carry (s : I) (tr : Travel M e (2*(k+1)) x s) : ¬Good (q B) s.val := by
    obtain ⟨p,w,wl,px,eff⟩ := tr
    rintro ⟨paint,cp⟩
    apply bx
    refine ⟨paint ∘ p,?_⟩
    intro i j ix jx eq
    have ne (i : I) (ix : i.val≠x.val) : (p i).val≠s.val := fun e =>
      ix (congrArg Fin.val (p.injective ((Fin.ext e).trans px.symm)))
    obtain ⟨v,vl,hit'⟩ := cp _ _ (ne i ix) (ne j jx) eq
    exact ⟨w++v,by simp only [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,eff,eff,hit']⟩
  exact cap (q B) (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri x y z xy xz yz
    (carry x ⟨1,[],by simp,rfl,fun _ => rfl⟩) (carry y g) (carry z h)
end SixOdd

namespace OddRoute
open ChromaticFive EdgeOrbitSix

open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+9*(k+1)+10*(l+1)+3*N := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  obtain ⟨u,T,tc,lands,ul⟩ := TwoPriceSixPrefix.to_three M a e c entry l k lk chain full v bad
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨color,_,tight⟩ := ColorBall.kernel A price ((k+1)+1*(l+1)) ((k+1)+2*(l+1)) ((k+1)+3*(l+1))
    (grow 1) (grow 2) (grow 3) (by omega) {x,y} (card_pair ne)

  let B := (k+1)+2*(l+1)+((k+1)+1*(l+1))
  have easy (i j : I) (eq : color i=color j) : Cheap M (B+h.length) (e i) (e j) := by
    rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
    · exact Cheap.refl _ _ _
    obtain ⟨r,rl,act⟩ := raw w
    have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
      have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
      rw [DFA.evalFrom_of_append,act,gate]
      rcases mem_insert.mp mem with one|two
      · rw [one,hit]
      · rw [mem_singleton.mp two]
    exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
      (same i (by simp)).trans (same j (by simp)).symm⟩
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
  obtain ⟨col,ok⟩ := SixOdd.colorTwo M a e c k entry full _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands r
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [B,h,n] at zl wl; simp only [List.length_append];omega⟩

end OddRoute

namespace ThirteenOdd
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem five_image {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
  let s (i : I) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤5 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset I).card := by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (e : I→Q) (c : Q→I)

def Full (k : ℕ) : Prop :=
  ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ

omit [Fintype Q] [DecidableEq Q] in
theorem chainSelf (k : ℕ) (full : Full M e c k) : NoChain M e c k k := by
  intro X Y xn xy yp _ sy
  let A := generator M e c k
  have reach (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans eq⟩
  obtain ⟨x,hx,a,out⟩ := WeightedBallGrowth.full_can_leave (action A) reach Y (xn.mono xy.le) yp
  exact out (sy x hx a a.property)

end ThirteenOdd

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

end LongReturns

/- Single-constraint escape at the three-point stage. The rational span
argument adapts the short fiber collision theorem of @neiam00 in R1.H1.R1.H2.R1.H2.R1. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive
variable {α Q : Type*} [Fintype Q]

theorem breakCount (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → ℚ) (e : Fin 3 → Q) (nz : ∀ q,f q≠0) :
    ∃ v : List α,v.length ≤ Fintype.card Q-1 ∧ (∑ i,f (M.evalFrom (e i) v))≠0 := by
  classical
  let Z : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin 3, LinearMap.proj i
  have Z_apply (g : Fin 3 → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin 3, x (e i) = 0 := by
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
    have pos : x ≠ 0 := fun he => nz (e 0) (congrFun (congrArg Subtype.val he) (e 0))
    let _ : Nontrivial (V 0) := ⟨x,0,pos⟩
    exact Module.finrank_pos
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  have escape : orbit r ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp only [orbit,hz,Fin.sum_univ_three] at hzero
    exact nz z (by linarith)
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

/-- In the presence of an isolated label, a hard triple must contain it once.
A single affine constraint replaces the three-way coloring. -/
theorem triple (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13) (a : α)
    (e : Fin 6 → Q) (c : Q → Fin 6) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q)) (four : PairIn M 4 25) : PairIn M 3 38 := by
  classical
  by_cases alive : ∀ x : Fin 6,∃ y : Fin 6,x≠y ∧ Cheap M 25 (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := three t ti
    exact ⟨i,j,ne,w,by simp [n] at wl;omega,h⟩
  push Not at alive
  obtain ⟨x,no⟩ := alive
  let f (q : Q) : ℚ := if c q=x then 2 else -1
  intro t _
  obtain ⟨w,wl,bad⟩ := breakCount M hs f t (by intro q;unfold f;split <;> norm_num)
  let r (i : Fin 3) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin 3) (ne : i≠j) (ed : Cheap M 25 (e (r i)) (e (r j))) : False := by
    obtain ⟨z,zl,eq⟩ := ed
    apply fail
    refine ⟨i,j,ne,(w++[a])++z,by simp;omega,?_⟩
    simp [DFA.evalFrom_of_append,entry];exact eq
  have inj : Function.Injective r := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  by_cases someX : ∃ i,r i=x
  · obtain ⟨i,hi⟩ := someX
    have form (j : Fin 3) : f (M.evalFrom (t j) w) = if j=i then 2 else -1 := by
      change (if r j=x then (2:ℚ) else -1)=_
      simp only [←hi,inj.eq_iff]
    apply bad
    simp only [form]
    exact (by decide +kernel : ∀ i : Fin 3,(∑ j : Fin 3, if j=i then (2:ℚ) else -1)=0) i
  push Not at someX
  let g : Fin 4 → Fin 6 := Fin.cases (motive:=fun _ : Fin 4 => Fin 6) x r
  have gi : Function.Injective g := by
    intro i j
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ l => exact fun h => (someX l h.symm).elim
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h => (someX k h).elim
      | succ l => exact fun h => congrArg Fin.succ (inj h)
  obtain ⟨i,j,ne,ed⟩ := four (e ∘ g) (ei.comp gi)
  have none (i j : Fin 4) (ij : i≠j) (p : Cheap M 25 (e (g i)) (e (g j))) : False := by
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h _ => h rfl
      | succ l => exact fun _ h => no (r l) (someX l).symm h
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ h => no (r k) (someX k).symm h.symm
      | succ l => exact fun h => hard k l (fun eq => h (congrArg Fin.succ eq))
  exact none i j ne ed

end LongReturns.EarlyThirteen


/- Project a hard five-cycle in the six-label graph, using that the sixth vertex has independent neighbors. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive Pentagon
abbrev J := Fin 6
abbrev K := Fin 5

private theorem common (N : K → Bool)
    (h : ∀ i j,N i=true → N j=true → adj i j=false) :
    ∃ x,∀ i,N i=true → adj x i=true := by
  revert N
  decide +kernel

private theorem symAdj (i j : K) : adj i j=true → adj j i=true := by
  revert i j;decide

variable {α Q : Type*} (M : DFA α Q) (e : J → Q)

private theorem triangular (B : ℕ) (hit : PairIn M 3 B) (i j k : J) :
    Cheap M B (e i) (e j) ∨ Cheap M B (e i) (e k) ∨ Cheap M B (e j) (e k) := by
  let t : Fin 3 → Q := ![e i,e j,e k]
  have yes : ∃ x y,x≠y ∧ Cheap M B (t x) (t y) := by
    by_cases inj : Function.Injective t
    · exact hit _ inj
    · unfold Function.Injective at inj
      push Not at inj
      obtain ⟨x,y,h,n⟩ := inj
      exact ⟨x,y,n,by rw [h];exact Cheap.refl _ _ _⟩
  obtain ⟨x,y,ne,h⟩ := yes
  by_contra! bad
  obtain ⟨ab,ac,bc⟩ := bad
  fin_cases x <;> fin_cases y <;> first | exact ne rfl | exact ab h | exact ac h | exact bc h | exact ab h.symm | exact ac h.symm | exact bc h.symm

theorem project (B L : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+L) (e i) (e j)) :
    ∃ (f : K → J) (π : J → K) (m : J),
      (∀ i,π (f i)=i) ∧ (∀ i,f i≠m) ∧ (∀ y,y≠m → ∃ i,f i=y) ∧
      (∀ x y,¬Cheap M B (e x) (e y) → adj (π x) (π y)=true) ∧
      (∀ i j,adj i j=true → ¬Cheap M (B+L) (e (f i)) (e (f j))) := by
  classical
  have up : PairIn M 3 (B+L) := by
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := hit t ti
    exact ⟨i,j,ne,w,by omega,h⟩
  obtain ⟨m,hole⟩ := SixOdd.findHole (fun i j => Cheap M (B+L) (e i) (e j))
    (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) (triangular M e _ up)
    (by rintro ⟨c,hc⟩;exact fail ⟨c,fun i j => hc i j (by omega) (by omega)⟩)
  have block : ¬∃ p : K → Fin 2,∀ i j,p i=p j → Cheap M (B+L) (e (m.succAbove i)) (e (m.succAbove j)) := by
    rintro ⟨p,hp⟩
    let g := Function.invFun m.succAbove
    have gf : Function.LeftInverse g m.succAbove := Function.leftInverse_invFun Fin.succAbove_right_injective
    apply hole
    refine ⟨p ∘ g,?_⟩
    intro i j im jm eq
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq (show i≠m from fun h => im (congrArg Fin.val h))
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq (show j≠m from fun h => jm (congrArg Fin.val h))
    exact hp x y (by simpa only [Function.comp_apply,gf x,gf y] using eq)
  obtain ⟨σ,lo,hi⟩ := Pentagon.extract M (e ∘ m.succAbove) B L hit block
  let f : K → J := m.succAbove ∘ σ
  have fi : Function.Injective f := Fin.succAbove_right_injective.comp σ.injective
  have out (i : K) : f i≠m := Fin.succAbove_ne m _
  have rest (y : J) (n : y≠m) : ∃ i,f i=y := by
    obtain ⟨i,h⟩ := Fin.exists_succAbove_eq n
    exact ⟨σ.symm i,by simp [f,h]⟩
  let N (i : K) := decide (¬Cheap M B (e m) (e (f i)))
  have ind (i j : K) (a : N i=true) (b : N j=true) : adj i j=false := by
    apply Bool.eq_false_iff.mpr
    intro ij
    rcases triangular M e B hit m (f i) (f j) with h|h|⟨w,wl,h⟩
    · exact of_decide_eq_true a h
    · exact of_decide_eq_true b h
    · exact hi i j ij ⟨w,by omega,h⟩
  obtain ⟨x,hx⟩ := common N ind
  let π (y : J) := if y=m then x else Function.invFun f y
  have left (i : K) : π (f i)=i := by
    simp only [π,if_neg (out i),Function.leftInverse_invFun fi i]
  have extra (i : K) (n : ¬Cheap M B (e m) (e (f i))) : adj (π m) (π (f i))=true := by
    rw [left,show π m=x by simp [π]]
    exact hx _ (decide_eq_true n)
  refine ⟨f,π,m,left,out,rest,?_,hi⟩
  intro u v n
  by_cases um : u=m
  · subst u
    by_cases vm : v=m
    · subst v;exact (n (Cheap.refl _ _ _)).elim
    obtain ⟨j,rfl⟩ := rest _ vm
    exact extra j n
  obtain ⟨i,rfl⟩ := rest _ um
  by_cases vm : v=m
  · subst v;exact symAdj _ _ (extra i (fun h => n h.symm))
  obtain ⟨j,rfl⟩ := rest _ vm
  rw [left,left]
  exact Bool.eq_true_of_not_eq_false (fun h => n (lo i j h))
end LongReturns.EarlyThirteen

/- Realize any four projected isometries and close the representative exactly once.
The fixed-center argument is the one used in Pentagon.motion. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive Pentagon
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
set_option maxHeartbeats 1800000 in
theorem travel (M : DFA α Q) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : K → Q) (c : Q → K) (ei : Function.Injective e) (sur : Function.Surjective c)
    (label : Q → K) (U : Set Q) (ins : ∀ i,e i∈U) (colors : ∀ i,label (e i)=i)
    (iso : ∀ v : List α,v.length≤3 → ∀ i j,radius (c (M.evalFrom (e i) v))
       (c (M.evalFrom (e j) v))=radius i j)
    (carry : ∀ v : List α,v.length≤3 → ∀ x∈U,M.evalFrom x (v++[a])∈U ∧
       label (M.evalFrom x (v++[a]))=c (M.evalFrom (e (label x)) v))
    (s : List α) (sl : s.length≤4) (σ : K → K)
    (isos : ∀ i j,radius (σ i) (σ j)=radius i j)
    (endstep : ∀ x∈U,M.evalFrom x s=e (σ (label x))) (x y : K) :
    ∃ w : List α,w.length≤20 ∧ ∃ p : K→K,p x=y ∧
      (∀ i j,radius (p i) (p j)=radius i j) ∧ ∀ i,M.evalFrom (e i) w=e (p i) := by
  classical
  obtain ⟨z,sz⟩ := onto σ isos y
  let L := {v : List α // v.length≤3}
  let A : DFA L K := {start := x,step := fun i v => c (M.evalFrom (e i) v.val),accept := Set.univ}
  have go : ∃ w : List L,A.evalFrom x w=z := by
    by_contra bad
    let T := univ.filter (fun i : K => ∃ w : List L,A.evalFrom x w=i)
    have non : T.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩
    have prop : T≠univ := by
      intro eq
      have hy : z∈T := eq ▸ mem_univ _
      exact bad (mem_filter.mp hy).2
    obtain ⟨u,cu,uniq⟩ := findCenter T non prop
    apply noFixed M 3 (by omega) reach e c ei sur u
    intro v vl
    let p (i : K) := c (M.evalFrom (e i) v)
    have st : T.image p ⊆ T := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,w++[⟨v,vl⟩],by rw [DFA.evalFrom_of_append,hw];rfl⟩
    have ps : Function.Surjective p := onto p (iso v vl)
    have pi := Finite.injective_iff_surjective.mpr ps
    have eq := eq_of_subset_of_card_le st (by rw [card_image_of_injective _ pi])
    have stable (i : K) : p i∈T ↔ i∈T := by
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
  let D := univ.erase z
  obtain ⟨v,hv⟩ := go
  obtain ⟨w,hw,wl⟩ := short_exit A x D ⟨v,by simp [D,hv]⟩
  have hit : A.evalFrom x w=z := by simpa [D] using hw
  have small : w.length≤4 := by simpa [D,card_erase_of_mem,K] using wl
  have act (u : List L) : ∃ r : List α,r.length≤4*u.length ∧
      (∀ i j,radius (A.evalFrom i u) (A.evalFrom j u)=radius i j) ∧
      ∀ q∈U,M.evalFrom q r∈U ∧ label (M.evalFrom q r)=A.evalFrom (label q) u := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ _ => rfl,fun _ h => ⟨h,rfl⟩⟩
    | cons b u ih =>
      obtain ⟨r,rl,g,h⟩ := ih
      have bl := b.property
      refine ⟨(b.val++[a])++r,by simp [Nat.mul_succ];omega,?_,?_⟩
      · exact fun i j => (g (A.step i b) (A.step j b)).trans (iso b.val bl i j)
      intro q hq
      obtain ⟨iin,move⟩ := carry b.val bl q hq
      rw [DFA.evalFrom_of_append]
      exact ⟨(h _ iin).1,(h _ iin).2.trans (congrArg (fun k => A.evalFrom k u) move)⟩
  obtain ⟨r,rl,g,h⟩ := act w
  refine ⟨r++s,by simp;omega,fun i => σ (A.evalFrom i w),(congrArg σ hit).trans sz,
    fun i j => (isos _ _).trans (g i j),?_⟩
  intro i
  rw [DFA.evalFrom_of_append,endstep _ (h _ (ins i)).1,(h _ (ins i)).2,colors]
end LongReturns.EarlyThirteen

/- Consistency on both possible representatives of the extra color. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive Pentagon
variable {α Q : Type*}

set_option maxHeartbeats 1600000 in
theorem rows (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q))
    (B : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+8) (e i) (e j)) :
    ∃ (U : Set J) (π : J → K) (P : List α → K → K),
      (∀ i,∃ x∈U,π x=i) ∧
      (∀ v,v.length≤3 → ∀ i j,radius (P v i) (P v j)=radius i j) ∧
      (∀ v,v.length≤3 → ∀ x∈U,c (M.evalFrom (e x) v)∈U ∧
         π (c (M.evalFrom (e x) v))=P v (π x)) := by
  classical
  obtain ⟨f,π,m,left,out,rest,hard,cycle⟩ := project M e B 8 hit fail
  let r (v : List α) (x : J) := c (M.evalFrom (e x) v)
  let P (v : List α) (i : K) := π (r v (f i))
  have raw (v : List α) (x : J) : M.evalFrom (e x) (v++[a])=e (r v x) := by
    simp [r,DFA.evalFrom_of_append,entry]
  have carry (g : K → J) (u : List α) (ul : u.length≤8)
      (act : ∀ i,M.evalFrom (e (f i)) u=e (g i)) :
      ∀ i j,radius (π (g i)) (π (g j))=radius i j := by
    apply metric (fun i => π (g i))
    intro i j h
    apply hard
    rintro ⟨w,wl,z⟩
    apply cycle i j h
    exact ⟨u++w,by simp;omega,by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,z]⟩
  have iso (v : List α) (vl : v.length≤3) :
      ∀ i j,radius (P v i) (P v j)=radius i j :=
    carry _ (v++[a]) (by simp;omega) (fun i => raw _ (f i))
  let U : Set J := {x | x ≠ m ∨ ∃ (v : List α) (i : K), v.length≤3 ∧ r v (f i)=x}
  have mem (i : K) : f i∈U := Or.inl (out i)
  refine ⟨U,π,P,fun i => ⟨f i,mem i,left i⟩,iso,?_⟩
  intro v vl x hx
  change r v x∈U ∧ π (r v x)=P v (π x)
  by_cases xm : x≠m
  · obtain ⟨i,rfl⟩ := rest x xm
    exact ⟨Or.inr ⟨v,i,vl,rfl⟩,by rw [left]⟩
  have ex : x=m := by simpa using xm
  subst x
  have keeps : r v m∈U := by
    by_cases eq : r v m=m
    · rw [eq];exact hx
    exact Or.inl eq
  refine ⟨keeps,?_⟩
  obtain ⟨u,i,ul,hi⟩ := (show ∃ (w : List α) (x : K),w.length≤3 ∧ r w (f x)=m from
    Or.resolve_left hx (not_not.mpr rfl))
  let A (j : K) := π (r v (r u (f j)))
  let D := P v ∘ P u
  have di : Function.Injective D := (Finite.injective_iff_surjective.mpr (onto (P v) (iso v vl))).comp
    (Finite.injective_iff_surjective.mpr (onto (P u) (iso u ul)))
  have ui := Finite.injective_iff_surjective.mpr (onto (P u) (iso u ul))
  have sur : Function.Surjective A := by
    apply onto
    apply carry (fun j => r v (r u (f j))) ((u++[a])++(v++[a])) (by simp;omega)
    intro j
    rw [DFA.evalFrom_of_append,raw,raw]
  have agree (j : K) (ne : j≠i) : A j=D j := by
    have miss : r u (f j)≠m := fun same => ne (ui (congrArg π (same.trans hi.symm)))
    obtain ⟨k,hk⟩ := rest _ miss
    simp only [A,D,Function.comp_apply,P,←hk,left]
  obtain ⟨j,hj⟩ := sur (D i)
  have eq : j=i := by
    by_contra ne
    exact ne (di ((agree j ne).symm.trans hj))
  subst j
  simpa only [A,D,Function.comp_apply,P,hi] using hj

end LongReturns.EarlyThirteen

/- A singular return of cost at most four closes the projected five-cycle. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive Pentagon
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1800000 in
theorem close (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (sur : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤3) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v)))
    (B : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+8) (e i) (e j)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤121 := by
  classical
  obtain ⟨U,π,P,reps,iso,carry⟩ := rows M a e c entry B hit fail
  let r (w : List α) (i : J) := c (M.evalFrom (e i) w)
  have raw (w : List α) (i : J) : M.evalFrom (e i) (w++[a])=e (r w i) := by
    simp [r,DFA.evalFrom_of_append,entry]
  choose x xu xp using reps
  choose inv hi using onto (P v) (iso v vl)
  let A (i : K) := r v (x (inv i))
  have inside (i : K) : A i∈U := (carry v vl _ (xu _)).1
  have proj (i : K) : π (A i)=i := by
    change π (c (M.evalFrom (e _) v))=_
    rw [(carry v vl _ (xu _)).2,xp,hi]
  have ai : Function.Injective A := Function.LeftInverse.injective (show Function.LeftInverse π A from proj)
  have equal : univ.image A=univ.image (r v) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem _ (mem_univ (x (inv i)))
    rw [card_image_of_injective _ ai,card_univ,Fintype.card_fin]
    have le : (univ.image (r v)).card≤6 := by simpa [J] using (univ.image (r v)).card_le_univ
    have ne : (univ.image (r v)).card≠(univ : Finset J).card := by
      intro he
      exact bad (by simpa [r,Set.injOn_univ] using card_image_iff.mp he)
    rw [card_univ,Fintype.card_fin] at ne
    omega
  have canonical (i : J) : r v i=A (π (r v i)) := by
    have h : r v i∈univ.image A := by rw [equal];exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    rw [←hj,proj]
  let E := e ∘ A
  let C := π ∘ c
  let label := π ∘ Function.invFun e
  let W := e '' U
  have lab (i : J) : label (e i)=π i := by simp only [label,Function.comp_apply,Function.leftInverse_invFun ei i]
  have eqC (w : List α) (wl : w.length≤3) (i : K) : C (M.evalFrom (E i) w)=P w i :=
    (carry w wl _ (inside i)).2.trans (congrArg (P w) (proj i))
  have step (w : List α) (wl : w.length≤3) :
      ∀ q∈W,M.evalFrom q (w++[a])∈W ∧
         label (M.evalFrom q (w++[a]))=C (M.evalFrom (E (label q)) w) := by
    rintro _ ⟨j,hj,rfl⟩
    rw [raw,lab,lab,eqC w wl]
    exact ⟨⟨r w j,(carry w wl j hj).1,rfl⟩,(carry w wl j hj).2⟩
  have closeStep : ∀ q∈W,M.evalFrom q (v++[a])=E (P v (label q)) := by
    rintro _ ⟨j,hj,rfl⟩
    rw [raw,lab]
    have h : π (r v j)=P v (π j) := (carry v vl _ hj).2
    exact congrArg e ((canonical j).trans (congrArg A h))
  have cSur : Function.Surjective C := (Function.LeftInverse.surjective (show Function.LeftInverse π A from proj)).comp sur
  have act := travel M n reach a E C (ei.comp ai) cSur label W
    (fun i => ⟨_,inside i,rfl⟩) (fun i => (lab _).trans (proj i))
    (by intro w wl i j;rw [eqC w wl,eqC w wl,iso w wl])
    step (v++[a]) (by simp;omega) (P v) (iso v vl) closeStep
  let t := a::(v++[a])
  let d (q : Q) := π (r v (c q))
  have ent (q : Q) : M.evalFrom q t=E (d q) := by
    simp only [t,DFA.evalFrom_cons,entry,raw]
    exact congrArg e (canonical _)
  have ds : Function.Surjective d := by
    intro i
    obtain ⟨q,hq⟩ := sur (x (inv i))
    exact ⟨q,by unfold d;rw [hq];exact proj i⟩
  obtain ⟨u,ul,loss⟩ := short_fiber_collision M hs d ds E (by decide)
  obtain ⟨w,q,all,wl⟩ := Pentagon.expand M E 20 act (u++t) _
    (fun i => by rw [DFA.evalFrom_of_append,ent]) loss
  refine ⟨t++w,⟨q,fun y => by rw [DFA.evalFrom_of_append,ent,all]⟩,?_⟩
  simp only [List.length_append] at wl ⊢
  have tl : t.length≤5 := by simp [t];omega
  simp [n,K] at ul
  omega

set_option maxHeartbeats 1800000 in
theorem bound (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (sur : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤3) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤141 := by
  classical
  let t := a::(v++[a])
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := ThirteenOdd.five_image M a e c entry v bad
  have tl : t.length≤5 := by simp [t];omega
  obtain ⟨five,four,_⟩ := SixPrice.costs M hs a rank t r5
  have b4 : PairIn M 4 25 := by
    intro f fi
    obtain ⟨i,j,ne,w,wl,h⟩ := four f fi
    exact ⟨i,j,ne,w,by omega,h⟩
  have three := triple M hs n a e c ei entry b4
  by_cases col : ∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (38+8) (e i) (e j)
  · obtain ⟨p,pc⟩ := col
    have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry p _ pc
    obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
    obtain ⟨x,xl,hx⟩ := drop M 4 _ four _ hu
    obtain ⟨y,yl,hy⟩ := drop M 3 _ three _ hx
    obtain ⟨z,zl,hz⟩ := drop M 2 _ two _ hy
    refine ⟨t++u++x++y++z,sync_of_one M (by
      simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz),?_⟩
    simp only [List.length_append,List.length_singleton] at zl ⊢
    omega
  obtain ⟨w,hw,b⟩ := close M hs n reach a e c ei sur entry v vl bad 38 three col
  exact ⟨w,hw,by omega⟩

end LongReturns.EarlyThirteen

/- A short exit from a kernel pair in a thirteen-state table. -/
namespace LongReturns.FourPool
open Finset PoolRows TwoPoolPartition CrossLayerWitness
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
section
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem invariantSplit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (inj : Function.Injective e) (onto : Function.Surjective c)
    (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (j m : ℕ) (jm : j≤ m) (cap : Fintype.card Q<Fintype.card I+2*m+j)
    (perm : ∀ s : List α,s.length≤ m → Function.Injective (row M e c s))
    (notFull : ¬∀ x : I,MulAction.orbit (Subgroup.closure (gen M e c (m+1))) x=Set.univ) :
    ∃ O : Finset I,O.Nonempty ∧ Oᶜ.Nonempty ∧ Invar M e c m O ∧
      (∀ w : List α,w.length≤ m+1 → Function.Injective (row M e c w) → ∀ x,row M e c w x∈O ↔ x∈O) ∧
      (Nav M e O (j+t.length) ∧ PoolEscape.CanExit M e O (j+t.length)) ∧
      (Nav M e Oᶜ (j+t.length) ∧ PoolEscape.CanExit M e Oᶜ (j+t.length)) := by
  classical
  push Not at notFull
  obtain ⟨i,proper⟩ := notFull
  let H := Subgroup.closure (gen M e c (m+1))
  let O := (MulAction.orbit H i).toFinset
  have omem (z : I) : z∈O ↔ z∈MulAction.orbit H i := Set.mem_toFinset
  have stay (w : List α) (wl : w.length≤ m+1) (wi : Function.Injective (row M e c w)) (x : I) :
      row M e c w x∈O ↔ x∈O := by
    let b := Equiv.ofBijective (row M e c w) (Finite.injective_iff_bijective.mp wi)
    have bm : b∈gen M e c (m+1) := ⟨w,wl,fun _ => rfl⟩
    let g : H := ⟨b,Subgroup.subset_closure bm⟩
    change g • x∈O ↔ x∈O
    rw [omem,omem,←MulAction.orbit_eq_iff,←MulAction.orbit_eq_iff,MulAction.orbit_smul]
  have oi : Invar M e c m O := fun w wl => stay w (by omega) (perm w wl)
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
  exact ⟨O,on,cn,oi,stay,nav O op oi cm,nav Oᶜ cip ci ccm⟩

end

abbrev I := Fin 6
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
include n reach ei onto

theorem cap (O : Finset I) (proper : O≠univ) (on : O.Nonempty) (stable : Invar M e c 3 O) :
    (pool c O).card≤O.card+4 := by
  have dn : Oᶜ.Nonempty := by
    by_contra! empty
    apply proper;simpa using congrArg (fun t : Finset I => tᶜ) empty
  have np : Oᶜ≠univ := by
    obtain ⟨i,hi⟩ := on
    intro eq
    exact (mem_compl.mp (show i∈Oᶜ from eq ▸ mem_univ _)) hi
  have step := grow M reach e c ei onto Oᶜ dn np 3 (by intro v vl i;simp [stable v vl i])
  have diff : pool c Oᶜ=(pool c O)ᶜ := by ext x;simp [pool]
  rw [diff,card_compl,card_compl,Fintype.card_fin] at step
  omega

theorem nested (O Y X : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yo : Y⊂O) (proper : O≠univ)
    (big : Invar M e c 3 O) (medium : Invar M e c 1 Y) (small : Invar M e c 1 X) : False := by
  classical
  have high := cap M e c n reach ei onto O proper ((xn.mono xy.le).mono yo.le) big
  have pp : pool c O ≠ univ := by
    obtain ⟨i,hi⟩ : ∃ i,i∉O := by by_contra! all;exact proper (eq_univ_of_forall all)
    obtain ⟨q,hq⟩ := onto i
    intro eq
    have mem : q∈pool c O := eq ▸ mem_univ _
    exact hi (hq ▸ (mem_filter.mp mem).2)
  let B := ball M e O 1
  have take (T : Finset I) (tn : T.Nonempty) (st : T⊆O) (inv : Invar M e c 1 T) :
      T.card+1≤(B.filter fun q => c q∈T).card := by
    have neq : (B.filter fun q => c q∈T)≠univ := by
      intro eq
      apply pp
      apply eq_univ_of_forall;intro q
      have mem : q∈B.filter (fun q => c q∈T) := eq ▸ mem_univ _
      exact mem_filter.mpr ⟨mem_univ _,st (mem_filter.mp mem).2⟩
    have h := short_ball M reach (T.image e) _ (tn.image _) neq 1 (by
      intro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨(mem_ball _ _ _ _ _).mpr ⟨i,st hi,w,wl,rfl⟩,(inv w wl i).mpr hi⟩)
    rwa [card_image_of_injective _ ei] at h
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xy.le).mp xy))
  have en : (O\Y).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset yo.le).mp yo))
  have a1 := take X xn (xy.le.trans yo.le) small
  have a2 := take (Y\X) dn (sdiff_subset.trans yo.le) (by intro v vl i;simp [medium v vl i,small v vl i])
  have a3 := take (O\Y) en sdiff_subset (by intro v vl i;simp [big v (by omega) i,medium v vl i])
  let D (T : Finset I) := B.filter (fun q => c q∈T)
  have sub (X Y : Finset I) (h : X⊆Y) : D X⊆D Y := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,h (mem_filter.mp m).2⟩
  have diff (X Y : Finset I) : D (Y\X)=D Y\D X := by ext q;simp [D];tauto
  change X.card+1≤(D X).card at a1
  change (Y\X).card+1≤(D (Y\X)).card at a2
  change (O\Y).card+1≤(D (O\Y)).card at a3
  rw [diff,card_sdiff_of_subset (sub X Y xy.le),card_sdiff_of_subset xy.le] at a2
  rw [diff,card_sdiff_of_subset (sub Y O yo.le),card_sdiff_of_subset yo.le] at a3
  have b1 := card_le_card xy.le
  have b2 := card_le_card yo.le
  have b3 := card_le_card (sub X Y xy.le)
  have b4 := card_le_card (sub Y O yo.le)
  have b5 : (D O).card≤B.card := card_filter_le _ _
  have bn : B.Nonempty := card_pos.mp (by omega)
  have ext := short_ball M reach B (pool c O) bn pp 2 (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (mem_ball _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := (big (v++w) (by simp;omega) i).mpr hi
    simpa [row,DFA.evalFrom_of_append] using h)
  omega
include entry good
theorem eject (S X : Finset I) (large : 3≤S.card) (proper : S≠univ) (stable : Invar M e c 3 S)
    (pair : X.card=2) (inside : X⊆S) (h : I) (hh : h∈X) :
    ∃ p : Equiv.Perm I,Row M e p 5 ∧ p h∉X := by
  classical
  have upper := cap M e c n reach ei onto S proper (card_pos.mp (by omega)) stable
  have reflect (T : Finset (Fin 6)) (k : ℕ) (kle : k≤3)
      (fwd : ∀ v : List α,v.length≤k → ∀ i∈T,row M e c v i∈T) : Invar M e c k T := by
    intro v vl i
    have inj := good v (vl.trans kle)
    have sub : T.image (row M e c v) ⊆ T := image_subset_iff.mpr (fwd v vl)
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj])
    refine ⟨fun hv => ?_,fwd v vl i⟩
    rw [←eq] at hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hv
    exact inj he ▸ hj
  by_contra! no
  have kept (v : List α) (vl : v.length≤3) : row M e c v h∈X := by
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v vl))
    exact no p (PhysicalCut.castRow M e c [a] entry v 4 (by omega))
  have force (k l : ℕ) (kl : k+l=3) (kle : k≤3) (lle : l≤3)
      (move : ¬Invar M e c k {h}) : Invar M e c l X := by
    have someMove : ∃ v : List α,v.length≤k ∧ row M e c v h≠h := by
      by_contra! fix
      exact move (reflect _ k kle (fun v vl i hi => by rw [mem_singleton.mp hi,fix v vl];simp))
    obtain ⟨u,ul,diff⟩ := someMove
    have shape : X={h,row M e c u h} := by
      have sub : {h,row M e c u h}⊆X := insert_subset_iff.mpr ⟨hh,singleton_subset_iff.mpr (kept u (ul.trans kle))⟩
      exact (eq_of_subset_of_card_le sub (by rw [pair,card_pair diff.symm])).symm
    apply reflect _ l lle
    intro v vl i hi
    have cases' : i=h ∨ i=row M e c u h := by simpa [shape] using hi
    rcases cases' with rfl|rfl
    · exact kept v (vl.trans lle)
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good u (ul.trans kle)))
    let q := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v (vl.trans lle)))
    apply no (p.trans q)
    have hcost := PoolRows.comp (PhysicalCut.castRow M e c [a] entry u k ul)
      (PhysicalCut.castRow M e c [a] entry v l vl)
    rw [show k+[a].length+(l+[a].length)=5 by simp;omega] at hcost
    exact hcost
  have inc : X⊂S := ssubset_of_subset_of_ne inside (by intro eq;rw [eq] at pair;omega)
  have one : {h}⊂X := ssubset_of_subset_of_ne (singleton_subset_iff.mpr hh)
    (by intro eq;rw [←eq,card_singleton] at pair;omega)
  have nx : ¬Invar M e c 2 X := fun st =>
    no_split M reach e c ei onto 2 3 (by decide) S X ⟨h,hh⟩ inc proper stable st (by omega)
  have nh : ¬Invar M e c 2 {h} := fun st =>
    no_split M reach e c ei onto 2 3 (by decide) S {h} (singleton_nonempty h) (lt_trans one inc) proper stable st (by omega)
  have sx : Invar M e c 1 X := force 2 1 rfl (by decide) (by decide) nh
  have sh : Invar M e c 1 {h} := by by_contra neg;exact nx (force 1 2 rfl (by decide) (by decide) neg)
  exact nested M e c n reach ei onto S X {h} (singleton_nonempty h) one inc proper stable sx sh

end LongReturns.FourPool


/- A four-color gain from moving every possible hole outside a kernel pair. -/
namespace LongReturns.FourPool
open Finset SixPalette ChromaticFive PoolRows DefectRow TwoPoolPartition PoolEscape
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
section
open ChromaticFive
variable {α Q : Type*}
set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 6 → Q} {a b i j : Fin 6}
    (edge : Cheap M B (e a) (e b)) (matchEdge : SixPalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

set_option maxHeartbeats 4000000 in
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

theorem colorFrom (M : DFA α Q) (e : Fin 6→Q) (B : ℕ)
    (away : ∀ x : Fin 6,∃ a b : Fin 6,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b)) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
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

end
section
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem single {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s : I → I) (S : Witness s) (A F : ℕ) (sr : Row M e s F) (mK : S.missed∈S.ker)
    (non : (univ.erase S.missed).Nonempty) (nav : Nav M e (univ.erase S.missed) A) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤t.length+F+
      RouteIteration.bank (SinglePointPool.price (Fintype.card I-1) A (Fintype.card Q-(Fintype.card I-1)+t.length) F) (Fintype.card I-1) := by
  classical
  let m := S.missed
  let D := univ.erase m
  have dc : D.card=Fintype.card I-1 := by simp [D]
  have dp : D≠univ := by intro eq;have h : m∈D := eq ▸ mem_univ _;exact notMem_erase _ _ h
  obtain ⟨w,wl,a,ha,exit⟩ := PhysicalCut.outside M reach e c ei onto D non dp
  let z := row M e c w
  have za : z a=m := by by_contra ne;exact exit (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have zr := PhysicalCut.castRow M e c t entry w (Fintype.card Q-D.card) wl
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have pick : ∃ y∈S.ker,y≠m := by
    by_cases eq : x=m
    · exact ⟨y,by simp [ker],eq ▸ xy.symm⟩
    · exact ⟨x,by simp [ker],eq⟩
  obtain ⟨y,yk,ym⟩ := pick
  have miss (x : I) : s x≠m := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [S.range] at mem;exact (mem_erase.mp mem).1
  obtain ⟨g,rg,one⟩ := SinglePointPool.reset M e m y a s z A (Fintype.card Q-D.card+t.length) F sr zr ym (mem_erase.mp ha).1
    (S.same _ mK _ yk) miss za nav
  obtain ⟨v,sync,b⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg D (S.range.le) one
  refine ⟨v,sync,?_⟩
  change v.length≤t.length+F+RouteIteration.bank (SinglePointPool.price D.card A (Fintype.card Q-D.card+t.length) F) D.card at b
  simpa only [dc] using b

end

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing) (a : α) (e : I→Q) (c : Q→I)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))

omit [Fintype Q] [DecidableEq Q] in
theorem kernelEdges (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (moves : ∀ i,∃ p : Equiv.Perm I,Row M e p 6 ∧ p i∉S.ker) :
    ∃ col : I→Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M 11 (e i) (e j) := by
  apply colorFrom
  intro i
  obtain ⟨p,pr,out⟩ := moves i
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have xin : x∈S.ker := by simp [ker]
  have yin : y∈S.ker := by simp [ker]
  have ne (x : I) (inK : x∈S.ker) : p.symm x≠i := by
    intro eq
    exact out (by rw [←eq,Equiv.apply_symm_apply];exact inK)
  obtain ⟨w,wl,eff⟩ := comp pr sr
  refine ⟨p.symm x,p.symm y,fun h => xy (p.symm.injective h),ne _ xin,ne _ yin,w,wl,?_⟩
  simp only [eff,Function.comp_apply,Equiv.apply_symm_apply,S.same x xin y yin]

omit [Fintype Q] [DecidableEq Q] in
theorem touched (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (O : Finset I) (nav : Nav M e O 3) (h : I) (hh : h∈O) (hit : h∈S.ker)
    (x : I) (hx : x∈O) : ∃ y,x≠y ∧ Cheap M 26 (e x) (e y) := by
  obtain ⟨p,pr,_,hp⟩ := nav {x} (singleton_nonempty _) (singleton_subset_iff.mpr hx) h hh
  have eq : p x=h := by simpa [eq_comm] using hp
  have cap : O.card≤6 := by simpa [I] using O.card_le_univ
  obtain ⟨w,wl,eff⟩ := comp pr sr
  rw [card_singleton] at wl
  have ex : 0 < (S.ker.erase h).card := by rw [card_erase_of_mem hit,S.size];decide
  obtain ⟨u,hu⟩ := card_pos.mp ex
  obtain ⟨diff,ku⟩ := mem_erase.mp hu
  refine ⟨p.symm u,?_,w,by omega,?_⟩
  · intro bad
    exact diff (by rw [←eq,bad,Equiv.apply_symm_apply])
  · rw [eff,eff,Function.comp_apply,Function.comp_apply,eq,Equiv.apply_symm_apply,S.same h hit u ku]

include reach n ei onto good entry
theorem oneExit (O : Finset I) (proper : O≠univ) (oi : Invar M e c 3 O)
    (s : I→I) (S : Witness s) (mO : S.missed∈O) (mK : S.missed∈S.ker)
    (out : ¬O⊆S.ker) (cross : ¬S.ker⊆O) :
    ∃ p : Equiv.Perm I,Row M e p 3 ∧ p S.missed∉S.ker := by
  classical
  let h := S.missed
  have on : O.Nonempty := ⟨_,mO⟩
  have high := cap M e c n reach ei onto O proper on oi
  have mov : ∃ w : List α,w.length≤2 ∧ row M e c w h≠h := by
    by_contra! fix
    have small : Invar M e c 2 {h} := by
      intro w wl i
      simp only [mem_singleton]
      have inj := good w (by omega)
      exact ⟨fun e => inj (e.trans (fix w wl).symm),fun e => e.symm ▸ fix w wl⟩
    have inc : {h}⊂O := ssubset_of_subset_of_ne (singleton_subset_iff.mpr mO)
      (by intro eq;apply out;rw [←eq];exact singleton_subset_iff.mpr mK)
    exact no_split M reach e c ei onto 2 3 (by decide) O {h} (singleton_nonempty h)
      inc proper oi small (by omega)
  obtain ⟨w,wl,wh⟩ := mov
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good w (by omega)))
  refine ⟨p,PhysicalCut.castRow M e c [a] entry w 2 wl,?_⟩
  intro inside
  apply cross
  have eq : {p h,h}=S.ker := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨inside,singleton_subset_iff.mpr mK⟩)
    (by rw [card_pair (show p h≠h from wh),S.size])
  rw [←eq]
  exact insert_subset_iff.mpr ⟨(oi w (by omega) h).mpr mO,singleton_subset_iff.mpr mO⟩

omit n reach ei onto good in
theorem rankFour (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (B : ℕ) (p : Equiv.Perm I) (pr : Row M e p B) (out : p S.missed∉S.ker) :
    ∃ z : List α,(univ.image (fun q => M.evalFrom q z)).card≤4 ∧ z.length≤11+B := by
  have sm := DefectRow.avoid s s S S p out
  obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ (comp (comp sr pr) sr)
  simp only [I,Fintype.card_fin] at sm
  change (univ.image (fun q => M.evalFrom q z)).card ≤ (univ.image (s ∘ p ∘ s)).card at rz
  exact ⟨z,by omega,by simp at zl;omega⟩

include hs
omit reach ei onto good in
theorem fast (t : List α) (tl : t.length=6) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (s : I→I) (S : Witness s) (sr : Row M e s 5)
    (moves : ∀ i,∃ p : Equiv.Perm I,Row M e p 6 ∧ p i∉S.ker)
    (esc : ∃ p : Equiv.Perm I,Row M e p 5 ∧ p S.missed∉S.ker) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  obtain ⟨col,_,cp⟩ := kernelEdges M e s S sr moves
  have four : PairIn M 4 22 := by
    convert ChromaticFourTail.step M hs (k:=4) (by decide) e [a] c entry col 11 cp using 1
    simp [n]
  let R := univ.image (fun q => M.evalFrom q t)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ R) r5 (by simp [n])
  let ix : T ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let f (i : Fin 5) : Q := (ix.symm i).val
  let g (q : Q) := ix ⟨M.evalFrom q t,st (mem_image_of_mem _ (mem_univ q))⟩
  have ent (q : Q) : M.evalFrom q t=f (g q) := by simp [f,g]
  have inj : Function.Injective f := fun _ _ eq => ix.symm.injective (Subtype.ext eq)
  obtain ⟨p,_,hp⟩ := ChromaticFive.colorThree M f inj _ four
  have three : PairIn M 3 39 := by
    convert ChromaticFourTail.step M hs (k:=3) (by decide) f t g ent p _ hp using 1
    simp [n,tl]
  obtain ⟨q,qr,out⟩ := esc
  obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 5 q qr out
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) z rz _ _ four three
  exact ⟨w,hw,by omega⟩

end LongReturns.FourPool


/- The four-step intermediate window on thirteen states. -/
namespace LongReturns.FourPool
open Finset ChromaticFive PoolRows DefectRow TwoPoolPartition PoolEscape
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
variable (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
variable (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
variable (entry : ∀ q,M.step q a=e (c q))
variable (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))

include hs n reach ei onto entry good
set_option maxHeartbeats 1800000 in
theorem branch
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (O : Finset I) (m : List α) (ml : m.length≤4)
    (oi : Invar M e c 3 O) (dn : Oᶜ.Nonempty)
    (nav : Nav M e O 3) (other : Nav M e Oᶜ 3)
    (esc : CanExit M e O 3)
    (cross : ¬∀ i,row M e c m i∈O ↔ i∈O)
    (S : Witness (row M e c m)) (mO : S.missed∈O) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  let s := row M e c m
  let t := a::(m++[a])
  have sr : Row M e s 5 := PhysicalCut.castRow M e c [a] entry m 4 ml
  have bad : ¬Function.Injective s := by
    obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
    exact fun h => xy (h (S.same x (by simp [ker]) y (by simp [ker])))
  have tl : t.length=6 := by
    have high : ¬m.length≤3 := fun le => bad (good _ le)
    simp [t];omega
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := ThirteenOdd.five_image M a e c entry m bad
  have proper : O≠univ := by
    obtain ⟨x,hx⟩ := dn
    exact fun eq => (mem_compl.mp hx) (eq ▸ mem_univ _)
  by_cases mK : S.missed∈S.ker
  swap
  · obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 0 1 ⟨[],by simp,fun _ => rfl⟩ mK
    obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) _ r5 _ rz
    exact ⟨w,hw,by omega⟩
  by_cases inc : O⊆S.ker
  · have oc := card_le_card inc
    rw [S.size] at oc
    by_cases one : O.card=1
    · obtain ⟨x,equal⟩ := card_eq_one.mp one
      have mx : S.missed=x := mem_singleton.mp (equal ▸ mO)
      have ed : Oᶜ=univ.erase S.missed := by ext z;simp [equal,mx]
      rw [ed] at dn other
      obtain ⟨w,hw,wl⟩ := single M reach e c ei onto [a] entry s S 3 5 sr mK dn other
      rw [n,Fintype.card_fin,List.length_singleton] at wl
      exact ⟨w,hw,wl.trans (by decide)⟩
    have two : O.card=2 := by have pos := card_pos.mpr (show O.Nonempty from ⟨_,mO⟩);omega
    have ker : S.ker=O := (eq_of_subset_of_card_le inc (by rw [two,S.size])).symm
    have stay := PhysicalCut.retains M reach e c ei onto O dn 3 3 le_rfl oi good
      (by simp [n,I]) two m ml
    obtain ⟨b,hb,collapse,same⟩ := GateBlockGeometry.block s S O ker mO stay
    exfalso
    apply cross
    intro i
    constructor
    · intro h;by_contra no
      have outside : s i∈Oᶜ := by rw [←same];exact mem_image_of_mem s (mem_compl.mpr no)
      exact (mem_compl.mp outside) h
    · intro hi
      change s i∈O
      rw [collapse i hi]
      exact hb
  by_cases inside : S.ker⊆O
  · have big : 3≤O.card := by
      have lt := card_lt_card (ssubset_of_subset_of_ne inside (fun eq => inc eq.symm.le))
      rw [S.size] at lt
      exact lt
    have escape := eject M a e c n reach ei onto entry good O S.ker big proper oi S.size inside _ mK
    refine fast M hs a e c n entry t tl r5 s S sr ?_ escape
    intro i
    by_cases hi : i∈O
    · obtain ⟨p,pr,out⟩ := esc i hi _ inc
      rw [S.size] at pr
      exact ⟨p,pr,out⟩
    · exact ⟨1,⟨[],by simp,fun _ => rfl⟩,fun h => hi (inside h)⟩
  obtain ⟨b,bk,bo⟩ := not_subset.mp inside
  have alive (x : I) : ∃ y,x≠y ∧ Cheap M 26 (e x) (e y) := by
    by_cases hx : x∈O
    · exact touched M e s S sr O nav _ mO mK x hx
    · exact touched M e s S sr Oᶜ other b (mem_compl.mpr bo) bk x (mem_compl.mpr hx)
  obtain ⟨q,qr,out⟩ := oneExit M a e c n reach ei onto entry good O proper oi s S mO mK inc inside
  obtain ⟨z,rz,zl⟩ := rankFour M a e c entry s S sr 3 q qr out
  obtain ⟨_,four,_⟩ := SixPrice.costs M hs a rank t r5
  rw [tl,n] at four
  change PairIn M 4 26 at four
  obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
  have three : PairIn M 3 38 := by
    convert ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp using 1
    simp [n]
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) z rz _ _ four three
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1200000 in
theorem four (rank : (univ.image (fun q => M.step q a)).card=6)
    (v : List α) (vl : v.length≤4) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  by_cases f3 : ThirteenOdd.Full M e c 3
  · have chain := ThirteenOdd.chainSelf M e c 3 f3
    obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 3 3 le_rfl chain f3 v bad
    exact ⟨w,hw,by omega⟩
  by_cases f4 : ThirteenOdd.Full M e c 4
  · have low := TwoPoolInheritance.inherit M reach e c ei onto 2 3 3 (by decide) le_rfl
      (by omega) good f3
    have chain : AdaptiveSixRoute.NoChain M e c 2 4 := by
      intro X Y xn xy yp sx sy
      apply low X Y xn xy yp
      · intro i hi g gh
        obtain ⟨u,ul,act⟩ := g.property
        exact sx i hi ⟨g.val,u,by omega,act⟩ gh
      · intro i hi g gh
        obtain ⟨u,ul,act⟩ := g.property
        exact sy i hi ⟨g.val,u,by omega,act⟩ gh
    obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 2 4 (by decide) chain f4 v bad
    exact ⟨w,hw,by omega⟩
  obtain ⟨O,on,dn,oi,stay,nav,other⟩ := invariantSplit M reach e c ei onto [a] entry
    2 3 (by decide) (by simp [n,I]) good f4
  obtain ⟨m,ml,cross⟩ := PhysicalCut.cross M reach e c ei onto O on dn 4 (by simp [n,I])
  have loss : ¬Function.Injective (row M e c m) := fun h => cross (stay m ml h)
  rcases GateBlockGeometry.classify (row M e c m) loss with low|high
  · have sr : Row M e (row M e c m) 5 := PhysicalCut.castRow M e c [a] entry m 4 ml
    obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ sr
    simp [I] at low
    have r : (univ.image (fun q => M.evalFrom q z)).card≤4 := by omega
    obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) z (by omega) z r
    exact ⟨w,hw,by simp at zl;omega⟩
  let S := Classical.choice high
  by_cases into : S.missed∈O
  · exact branch M hs a n reach e c ei onto entry good rank O m ml oi dn nav.1 other.1 nav.2 cross S into
  have ci : Invar M e c 3 Oᶜ := by intro w wl x;simp [oi w wl x]
  have out : ¬∀ i,row M e c m i∈Oᶜ ↔ i∈Oᶜ := by
    intro h
    apply cross
    intro i
    exact not_iff_not.mp (by simpa only [mem_compl] using h i)
  exact branch M hs a n reach e c ei onto entry good rank Oᶜ m ml ci (by simpa using on) other.1
    (by simpa using nav.1) other.2 out S (mem_compl.mpr into)

end LongReturns.FourPool

/- A pair of cross-intersecting families of two-sets with two disjoint
edges in each has a unique common edge as soon as each has two adjacent
edges. Every adjacent pair in either family contains that edge. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix

theorem cover {X U V : Edge} (x : X.card=2) (uv : Disjoint U V)
    (xu : ¬Disjoint X U) (xv : ¬Disjoint X V) : X⊆U∪V := by
  obtain ⟨a,ax,au⟩:=not_disjoint_iff.mp xu
  obtain ⟨b,bx,bv⟩:=not_disjoint_iff.mp xv
  have ab : a≠b:=fun eq => disjoint_left.mp uv au (eq ▸ bv)
  have eq : ({a,b}:Edge)=X:=eq_of_subset_of_card_le
    (by simp [insert_subset_iff,ax,bx]) (by rw [card_pair ab,x])
  rw [←eq]
  simp [insert_subset_iff,au,bv]

theorem inside {X U V : Edge} (x : X.card=2) (u : U.card=2) (sub : X⊆U∪V)
    (ne : X≠U) : ¬Disjoint X V := by
  intro dis
  apply ne
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  exact (mem_union.mp (sub hi)).resolve_right (disjoint_left.mp dis hi)

theorem center {H F : Edge → Prop}
    (hc : ∀ T,H T → T.card=2) (fc : ∀ T,F T → T.card=2)
    (hd : ∃ U V,H U ∧ H V ∧ Disjoint U V)
    (fd : ∃ P Q,F P ∧ F Q ∧ Disjoint P Q)
    (cross : ∀ U V,H U → F V → ¬Disjoint U V)
    {A B C D : Edge} (ha : H A) (hb : H B) (ab : A≠B) (ab' : ¬Disjoint A B)
    (fc' : F C) (fd' : F D) (cd : C≠D) (cd' : ¬Disjoint C D) :
    ∃ T,(T=A ∨ T=B) ∧ (T=C ∨ T=D) ∧ ∀ Z,H Z → F Z → Z=T := by
  obtain ⟨U,V,hu,hv,uv⟩:=hd
  obtain ⟨P,Q,fp,fq,pq⟩:=fd
  have inH (X : Edge) (h : H X) : X⊆P∪Q :=
    cover (hc X h) pq (cross X P h fp) (cross X Q h fq)
  have inF (X : Edge) (h : F X) : X⊆U∪V :=
    cover (fc X h) uv (fun d => cross U X hu h d.symm) (fun d => cross V X hv h d.symm)
  have same (R S : Edge) (rh : H R) (sf : F S) (ru : R≠U) (rv : R≠V) (sp : S≠P) (sq : S≠Q) : R=S:=by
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
    have singleton (T : Edge) (card : T.card=2) (it : i∈T)
        (tx : ¬Disjoint T X) (ty : ¬Disjoint T Y) : ∃ j,j∈X ∧ j∈Y ∧ T={i,j}:=by
      obtain ⟨j,jt,jx⟩:=not_disjoint_iff.mp tx
      have ij : i≠j:=fun h => ix (h ▸ jx)
      have eq : ({i,j}:Edge)=T:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,it,jt]) (by rw [card_pair ij,card])
      obtain ⟨z,zt,zy⟩:=not_disjoint_iff.mp ty
      rw [←eq,mem_insert,mem_singleton] at zt
      exact ⟨j,jx,(zt.resolve_left (fun h => iy (h ▸ zy))) ▸ zy,eq.symm⟩
    obtain ⟨j,jx,jy,r⟩:=singleton R (hc R rh) ir xr (cross R Y rh hy)
    obtain ⟨k,kx,ky,s⟩:=singleton S (fc S sf) is' (fun d => cross X S hx sf d.symm) ys
    have jk : j=k:=by
      by_contra ne
      have xx : ({j,k}:Edge)=X:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jx,kx]) (by rw [card_pair ne,hc X hx])
      have yy : ({j,k}:Edge)=Y:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jy,ky]) (by rw [card_pair ne,fc Y hy])
      have exy := xx.symm.trans yy
      have fx : F X := exy.symm ▸ hy
      rcases ux with rfl|rfl
      · exact cross V _ hv fx uv.symm
      · exact cross U _ hu fx uv
    rw [r,s,jk]
  have other {M N X Y : Edge} (mn : M≠N) (meet : ¬Disjoint M N) (d : Disjoint X Y) :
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


theorem obstruction {G : Set Perm}
    (reach : ∀i j,∃w : List G,(action G).evalFrom i w=j)
    (H F : Edge → Prop)
    (hc : ∀ T,H T → T.card=2) (fc : ∀ T,F T → T.card=2)
    (hd : ∃ U V,H U ∧ H V ∧ Disjoint U V)
    (fd : ∃ P Q,F P ∧ F Q ∧ Disjoint P Q)
    (cross : ∀ U V,H U → F V → ¬Disjoint U V)
    {A B C D : Edge} (ha : H A) (hb : H B) (ab : A≠B) (ab' : ¬Disjoint A B)
    (fc' : F C) (fd' : F D) (cd : C≠D) (cd' : ¬Disjoint C D)
    (forward : ∀ b : G,H (push b.val A) ∧ H (push b.val B))
    (backward : ∀ b : G,F (back b C) ∧ F (back b D)) : False := by
  obtain ⟨T,ht,tf,uniq⟩:=center hc fc hd fd cross ha hb ab ab' fc' fd' cd cd'
  have th : H T:=by rcases ht with rfl|rfl <;> assumption
  have keep (b : G) : push b.val T=T:=by
    have rev : F (back b T):=by rcases tf with rfl|rfl;exact (backward b).1;exact (backward b).2
    have re (U : Edge) : back b (push b.val U)=U:=by simp [back,push,image_image,Function.comp_def]
    have ne : push b.val A≠push b.val B:=by
      intro h
      exact ab ((re A).symm.trans ((congrArg (back b) h).trans (re B)))
    have meet : ¬Disjoint (push b.val A) (push b.val B):=by
      obtain ⟨z,za,zb⟩:=not_disjoint_iff.mp ab'
      exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem b.val za,mem_image_of_mem b.val zb⟩
    obtain ⟨R,hr,rf,_⟩:=center hc fc hd fd cross (forward b).1 (forward b).2 ne meet fc' fd' cd cd'
    have rh : H R:=by rcases hr with rfl|rfl;exact (forward b).1;exact (forward b).2
    have fr : F R:=by rcases rf with rfl|rfl <;> assumption
    have key:=uniq R rh fr
    rw [key] at hr
    have land : H (back b T):=by
      rcases hr with h|h
      · rw [h,re];exact ha
      · rw [h,re];exact hb
    have fixed:=uniq _ land rev
    exact back_inj b (by rw [re,fixed])
  have sizeT:=hc T th
  have proper : T≠univ:=by intro eq; rw [eq,card_univ,Fintype.card_fin] at sizeT;omega
  obtain ⟨x,hx,b,out⟩:=WeightedBallGrowth.full_can_leave (action G) reach T (card_pos.mp (by omega)) proper
  exact out (keep b ▸ (show (action G).step x b∈push b.val T from mem_image_of_mem _ hx))

end LongReturns.FourMoves

/- No two-hole escape in a strongly connected permutation action
needs more than four letters, independent of the alphabet. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix

theorem apart (H : Edge → Prop) (size : ∀ E,H E → E.card=2) (start : ∃ E,H E)
    (none : ∀ i : I,∃ E,H E ∧ i∉E)
    (large : ∀ C : Edge,C.card≤3 → (∀ E,H E → E⊆C) → False) :
    ∃ E G,H E ∧ H G ∧ Disjoint E G := by
  classical
  by_contra! meet
  let B:=univ.filter H
  have mem (E : Edge) : E∈B ↔ H E:=by simp [B]
  obtain ⟨E,he⟩:=start
  obtain ⟨C,cc,cv⟩:=TwoHoleEscape.triangle B ⟨E,(mem E).mpr he⟩ (by simpa only [mem] using size)
    (by simpa only [mem] using none)
    (fun X hx Y hy => not_disjoint_iff_nonempty_inter.mp (meet X Y ((mem X).mp hx) ((mem Y).mp hy)))
  exact large C cc (fun U hu => cv U ((mem U).mpr hu))

set_option maxHeartbeats 900000 in
theorem moves {A : Set Perm} (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A, w.length≤4 ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  by_contra! blocked
  let D:=action A
  let L (w : List A) := H.image (fun i => D.evalFrom i w)
  let R (w : List A) := pre A F w
  let U (E : Edge) := ∃ w : List A,w.length≤2 ∧ L w=E
  let V (E : Edge) := ∃ w : List A,w.length≤2 ∧ R w=E
  have crossed (u v : List A) (le : u.length+v.length≤4) : ¬Disjoint (L u) (R v):=by
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by simpa using le))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have lc (w : List A) : (L w).card=2:=by
    obtain ⟨p,hp⟩:=eval_perm A w
    simp only [L,D,hp,card_image_of_injective _ p.injective,holes]
  have rc (w : List A) : (R w).card=2:=(size A F _ ((mem_orb A F _).mpr ⟨w,rfl⟩)).trans forbid
  have uc (E : Edge) (h : U E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc (E : Edge) (h : V E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have lv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,w.length≤n → L w⊆C) :
      2+n≤C.card:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at small;omega
    have b:=short_ball D reach H C (card_pos.mp (by omega)) proper n
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have rv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,w.length≤n → R w⊆C) :
      2+n≤C.card:=by
    have cf : Fᶜ≠univ:=by
      intro eq;have h:=congrArg Finset.card eq
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty:=card_pos.mp (by rw [card_compl];simp;omega)
    have b:=short_ball D reach Cᶜ Fᶜ cn cf n (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (sub w wl ((mem_pre _ _ _ _).mpr h))))
    rw [card_compl,card_compl,forbid] at b
    simp at b
    omega
  have ud : ∃ E G,U E ∧ U G ∧ Disjoint E G:=by
    apply apart U uc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have nn : (Hᶜ).Nonempty:=card_pos.mp (by rw [card_compl,holes];decide)
      have proper : ({i} : Edge)ᶜ≠univ:=by simp
      have b:=short_ball D reach Hᶜ ({i} : Edge)ᶜ nn proper 2 (by
        intro x hx w wl
        obtain ⟨y,hy,eq⟩:=mem_image.mp (all _ ⟨w,wl,rfl⟩)
        obtain ⟨p,hp⟩:=eval_perm A w
        apply mem_compl.mpr
        intro h
        have e := (mem_singleton.mp h).trans eq.symm
        change (action A).evalFrom x w=(action A).evalFrom y w at e
        rw [hp,hp] at e
        exact (mem_compl.mp hx) ((p.injective e).symm ▸ hy))
      rw [card_compl,card_compl,holes] at b
      simp at b
    · intro C cc sub
      have b:=lv 2 C (by omega) (fun w wl => sub _ ⟨w,wl,rfl⟩)
      omega
  have vd : ∃ E G,V E ∧ V G ∧ Disjoint E G:=by
    apply apart V vc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have fp : F≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at forbid;omega
      have b:=short_ball D reach {i} F (by simp) fp 2 (by
        intro x hx w wl
        have ix : x=i:=by simpa using hx
        exact ix ▸ (mem_pre _ _ _ _).mp (all _ ⟨w,wl,rfl⟩))
      rw [card_singleton,forbid] at b;omega
    · intro C cc sub
      have b:=rv 2 C (by omega) (fun w wl => sub _ ⟨w,wl,rfl⟩)
      omega
  obtain ⟨u,ul,ue⟩ : ∃ u : List A,u.length≤1 ∧ L []≠L u:=by
    by_contra! eq
    have b:=lv 1 (L []) (by rw [lc];decide) (fun w wl => (eq w wl).ge)
    rw [lc] at b;omega
  obtain ⟨v,vl,ve⟩ : ∃ v : List A,v.length≤1 ∧ R []≠R v:=by
    by_contra! eq
    have b:=rv 1 (R []) (by rw [rc];decide) (fun w wl => (eq w wl).ge)
    rw [rc] at b;omega
  have um : ¬Disjoint (L []) (L u):=by
    intro d
    have le : (L []∪L u).card≤4:=by rw [card_union_of_disjoint d,lc,lc]
    have b:=rv 3 _ le (fun w wl => cover (rc _) d
      (fun h => crossed [] w (by simp;omega) h.symm) (fun h => crossed u w (by omega) h.symm))
    omega
  have vm : ¬Disjoint (R []) (R v):=by
    intro d
    have le : (R []∪R v).card≤4:=by rw [card_union_of_disjoint d,rc,rc]
    have b:=lv 3 _ le (fun w wl => cover (lc _) d (crossed w [] (by simp;omega)) (crossed w v (by omega)))
    omega
  have cross (E G : Edge) (e : U E) (g : V G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have front (w : List A) (wl : w.length≤1) (b : A) : U (push b.val (L w)):=by
    refine ⟨w++[b],by simp;omega,?_⟩
    simp [push,L,image_image,DFA.evalFrom_of_append,Function.comp_def,D,action]
  have rev (w : List A) (wl : w.length≤1) (b : A) : V (back b (R w)):=
    ⟨b::w,by simp;omega,pre_cons _ _ _ _⟩
  exact obstruction reach U V uc vc ud vd cross ⟨[],by simp,rfl⟩ ⟨u,by omega,rfl⟩ ue um
    ⟨[],by simp,rfl⟩ ⟨v,by omega,rfl⟩ ve vm
    (fun b => ⟨front _ (by simp) b,front _ ul b⟩) (fun b => ⟨rev _ (by simp) b,rev _ vl b⟩)

end LongReturns.FourMoves

/- Price the six-label route with a uniform bound on positive two-hole
avoidance, and price the final two-colour correction using actual two-step
ball growth. Adapted from ColorBall, SixOdd and OddRoute. -/
namespace LongReturns
namespace FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth ColorBall

def Escape (A : Set Perm) (p : A → ℕ) (B : ℕ) := ∀ H F : Edge,H.card=2 → F.card=2 →
    ∃ w : List A,cost p w≤B ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F

theorem kernel (A : Set Perm) (p : A → ℕ) (B v : ℕ) (esc : Escape A p B)
    (four : Growth (action A) p v 4) (room : v≤B) (K : Edge) (kk : K.card=2) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p B K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply ColorBall.cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := esc Tᶜ K cc kk
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩


end FourMoves

namespace SixOdd
open Finset ChromaticFive
variable {α Q : Type*}
private theorem allThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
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



theorem bySpread (M : DFA α Q) (e : I→Q) (C : ℕ)
    (moves : ∀ x : I,∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ Travel M e C x y ∧ Travel M e C x z)
    (B : ℕ) (hit : PairIn M 3 B) :
    ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (B+C) (e i) (e j) := by
  classical
  let q (K : ℕ) (i j : I) := Cheap M K (e i) (e j)
  have tri (i j k : I) : q B i j ∨ q B i k ∨ q B j k := allThree M hit _ _ _
  have up {i j : I} (h : q B i j) : q (B+C) i j := by
    obtain ⟨w,wl,eff⟩ := h
    exact ⟨w,by omega,eff⟩
  have tri' (i j r : I) : q (B+C) i j ∨ q (B+C) i r ∨ q (B+C) j r :=
    (tri i j r).imp up (Or.imp up up)
  by_contra fail
  have bad : ¬Good (q (B+C)) 6 := by
    rintro ⟨p,cp⟩
    exact fail ⟨p,fun i j => cp i j (by omega) (by omega)⟩
  obtain ⟨x,bx⟩ := findHole (q (B+C)) (fun i => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri' bad
  obtain ⟨y,z,xy,xz,yz,g,h⟩ := moves x
  have carry (s : I) (tr : Travel M e (C) x s) : ¬Good (q B) s.val := by
    obtain ⟨p,w,wl,px,eff⟩ := tr
    rintro ⟨paint,cp⟩
    apply bx
    refine ⟨paint ∘ p,?_⟩
    intro i j ix jx eq
    have ne (i : I) (ix : i.val≠x.val) : (p i).val≠s.val := fun e =>
      ix (congrArg Fin.val (p.injective ((Fin.ext e).trans px.symm)))
    obtain ⟨v,vl,hit'⟩ := cp _ _ (ne i ix) (ne j jx) eq
    exact ⟨w++v,by simp only [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,eff,eff,hit']⟩
  exact cap (q B) (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri x y z xy xz yz
    (carry x ⟨1,[],by simp,rfl,fun _ => rfl⟩) (carry y g) (carry z h)
end SixOdd

namespace FourMoves
open ChromaticFive EdgeOrbitSix
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem escapeFour {A : Set Perm} (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (p : A → ℕ) (K : ℕ) (fp : ∀ b,p b≤K) : Escape A p (4*K) := by
  intro H F h f
  obtain ⟨w,wl,d⟩:=moves reach H F h f
  have costMax (z : List A) : cost p z≤z.length*K:=by
    induction z with
    | nil => simp
    | cons b z ih =>
      simp only [cost_cons,List.length_cons,Nat.succ_mul]
      have :=fp b
      omega
  exact ⟨w,(costMax w).trans (Nat.mul_le_mul_right _ wl),d⟩

theorem weightedSpread {α Q : Type*} (M : DFA α Q) (e : I→Q)
    (A : Set Perm) (p : A→ℕ) (C : ℕ) (grow : Growth (action A) p C 2)
    (raw : ∀ w : List A,∃ z : List α,z.length≤cost p w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w)) (x : I) :
    ∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ SixOdd.Travel M e C x y ∧ SixOdd.Travel M e C x z := by
  have leave (U : Edge) (sz : U.card≤2) : ∃ y,y∉U ∧ SixOdd.Travel M e C x y:=by
    have proper : U≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sz;omega
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤C ∧ (action A).evalFrom x w∉U:=by
      by_contra! all
      have b:=grow {x} U (by simp) proper (by
        intro i hi v vl
        have ix : i=x:=by simpa using hi
        exact ix ▸ all _ vl)
      rw [card_singleton] at b;omega
    obtain ⟨g,hg⟩:=eval_perm A w
    obtain ⟨u,ul,hu⟩:=raw w
    exact ⟨_,hit,g,u,ul.trans wl,(hg _).symm,fun i => by rw [hu,hg]⟩
  obtain ⟨y,hy,a⟩:=leave {x} (by simp)
  obtain ⟨z,hz,b⟩:=leave {x,y} (card_le_two)
  simp only [mem_insert,mem_singleton,not_or] at hy hz
  exact ⟨y,z,Ne.symm hy,Ne.symm hz.1,Ne.symm hz.2,a,b⟩

set_option maxHeartbeats 1000000 in
theorem route {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v))
    (W : ℕ) (hw : (k+1)+3*(l+1)≤W)
    (pass : ∀ p : generator M e c k → ℕ,
      (∀ i j,∃ u : List (generator M e c k),(action _).evalFrom i u=j) →
      (∀ b,p b≤k+1) → (∀ b,b.val∈generator M e c l → p b≤l+1) →
      Escape (generator M e c k) p W) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+4*(k+1)+5*(l+1)+2*W+3*N := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  obtain ⟨u,T,tc,lands,ul⟩ := TwoPriceSixPrefix.to_three M a e c entry l k lk chain full v bad
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨color,_,tight⟩ := kernel A price W ((k+1)+3*(l+1)) (pass price move maxprice cp)
    (grow 3) hw {x,y} (card_pair ne)
  let B:=W
  have easy (i j : I) (eq : color i=color j) : Cheap M (B+h.length) (e i) (e j) := by
    rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
    · exact Cheap.refl _ _ _
    obtain ⟨r,rl,act⟩ := raw w
    have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
      have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
      rw [DFA.evalFrom_of_append,act,gate]
      rcases mem_insert.mp mem with one|two
      · rw [one,hit]
      · rw [mem_singleton.mp two]
    exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
      (same i (by simp)).trans (same j (by simp)).symm⟩
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
  obtain ⟨col,ok⟩ := SixOdd.bySpread M e _ (weightedSpread M e A price _ (grow 1) raw) _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands r
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [B,h,n] at zl wl; simp only [List.length_append];omega⟩




theorem fullThree {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q)) (n : Fintype.card Q=13)
    (full : ThirteenOdd.Full M e c 3)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) (vl : v.length≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤141 := by
  obtain ⟨w,hw,wl⟩:=route M hs a e c entry 13 n (by decide) 3 3 le_rfl
    (ThirteenOdd.chainSelf M e c 3 full) full v bad 16 (by decide)
    (fun p move maxP _ => escapeFour move p 4 maxP)
  exact ⟨w,hw,by omega⟩

end FourMoves
end LongReturns

/- Positive two-hole avoidance with two prices. If the budget of twice
the sum of the prices fails, the two pairs must coincide in an entire
cheap orbit. Three full moves and one cheap move always suffice. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth

theorem sameStable {A : Set Perm} (cheap : A→Prop)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (X Y : Edge) (x : X.card=2) (y : Y.card=2) (inter : ¬Disjoint X Y)
    (sx : Stable (action A) cheap X) (sy : Stable (action A) cheap Y) : X=Y:=by
  by_contra neq
  have less : X∩Y⊂Y:=by
    refine ⟨inter_subset_right,?_⟩
    intro s
    exact neq (eq_of_subset_of_card_le (s.trans inter_subset_left) (by omega)).symm
  have proper : Y≠univ:=by intro t;rw [t,card_univ,Fintype.card_fin] at y;omega
  apply chain (X∩Y) Y (not_disjoint_iff_nonempty_inter.mp inter) less proper _ sy
  intro i hi b cb
  exact mem_inter.mpr ⟨sx i (mem_inter.mp hi).1 b cb,sy i (mem_inter.mp hi).2 b cb⟩

set_option maxHeartbeats 2200000 in
theorem forced {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2)
    (W : ℕ) (room : 2*(K+L₀)≤W)
    (blocked : ∀ w : List A,cost p w≤W → ¬Disjoint (H.image (fun i => (action A).evalFrom i w)) F) :
    W<3*K+L₀ ∧ H=F ∧ Stable (action A) cheap F:=by
  classical
  have grows:=grow (action A) p cheap L₀ K lk cp fp reach chain
  let D:=action A
  let L (w : List A) := H.image (fun i => D.evalFrom i w)
  let R (w : List A) := pre A F w
  let U (E : Edge) := ∃ w : List A,cost p w≤K+L₀ ∧ L w=E
  let V (E : Edge) := ∃ w : List A,cost p w≤K+L₀ ∧ R w=E
  have crossed (u v : List A) (le : cost p u+cost p v≤W) : ¬Disjoint (L u) (R v):=by
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by simpa only [cost_append] using le))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have lc (w : List A) : (L w).card=2:=by
    obtain ⟨p,hp⟩:=eval_perm A w
    simp only [L,D,hp,card_image_of_injective _ p.injective,holes]
  have rc (w : List A) : (R w).card=2:=(size A F _ ((mem_orb A F _).mpr ⟨w,rfl⟩)).trans forbid
  have uc (E : Edge) (h : U E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc (E : Edge) (h : V E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have lv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,cost p w≤K+n*L₀ → L w⊆C) :
      2+(n+1)≤C.card:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at small;omega
    have b:=grows n H C (card_pos.mp (by omega)) proper
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have rv (n : ℕ) (C : Edge) (small : C.card≤4) (sub : ∀ w : List A,cost p w≤K+n*L₀ → R w⊆C) :
      2+(n+1)≤C.card:=by
    have cf : Fᶜ≠univ:=by
      intro eq;have h:=congrArg Finset.card eq
      rw [card_compl,forbid] at h
      norm_num at h
    have cn : (Cᶜ).Nonempty:=card_pos.mp (by rw [card_compl];simp;omega)
    have b:=grows n Cᶜ Fᶜ cn cf (by
      intro x hx w wl
      exact mem_compl.mpr (fun h => (mem_compl.mp hx) (sub w wl ((mem_pre _ _ _ _).mpr h))))
    rw [card_compl,card_compl,forbid] at b
    simp at b
    omega
  have ud : ∃ E G,U E ∧ U G ∧ Disjoint E G:=by
    apply apart U uc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have nn : (Hᶜ).Nonempty:=card_pos.mp (by rw [card_compl,holes];decide)
      have proper : ({i} : Edge)ᶜ≠univ:=by simp
      have b:=grows 1 Hᶜ ({i} : Edge)ᶜ nn proper (by
        intro x hx w wl
        obtain ⟨y,hy,eq⟩:=mem_image.mp (all _ ⟨w,by simpa using wl,rfl⟩)
        obtain ⟨p,hp⟩:=eval_perm A w
        apply mem_compl.mpr
        intro h
        have e := (mem_singleton.mp h).trans eq.symm
        change (action A).evalFrom x w=(action A).evalFrom y w at e
        rw [hp,hp] at e
        exact (mem_compl.mp hx) ((p.injective e).symm ▸ hy))
      rw [card_compl,card_compl,holes] at b
      simp at b
    · intro C cc sub
      have b:=lv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  have vd : ∃ E G,V E ∧ V G ∧ Disjoint E G:=by
    apply apart V vc ⟨_,[],by simp,rfl⟩
    · intro i
      by_contra! all
      have fp' : F≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at forbid;omega
      have b:=grows 1 {i} F (by simp) fp' (by
        intro x hx w wl
        have ix : x=i:=by simpa using hx
        exact ix ▸ (mem_pre _ _ _ _).mp (all _ ⟨w,by simpa using wl,rfl⟩))
      rw [card_singleton,forbid] at b;omega
    · intro C cc sub
      have b:=rv 1 C (by omega) (fun w wl => sub _ ⟨w,by simpa using wl,rfl⟩)
      omega
  obtain ⟨u,ul,ue⟩ : ∃ u : List A,cost p u≤K ∧ L []≠L u:=by
    by_contra! eq
    have b:=lv 0 (L []) (by rw [lc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [lc] at b;omega
  obtain ⟨v,vl,ve⟩ : ∃ v : List A,cost p v≤K ∧ R []≠R v:=by
    by_contra! eq
    have b:=rv 0 (R []) (by rw [rc];decide) (fun w wl => (eq w (by simpa using wl)).ge)
    rw [rc] at b;omega
  have um (z : List A) (zl : cost p z≤K) : ¬Disjoint (L []) (L z):=by
    intro d
    have le : (L []∪L z).card≤4:=by rw [card_union_of_disjoint d,lc,lc]
    have b:=rv 2 _ le (fun w wl => cover (rc _) d
      (fun h => crossed [] w (by simp;omega) h.symm) (fun h => crossed z w (by omega) h.symm))
    omega
  have vm (z : List A) (zl : cost p z≤K) : ¬Disjoint (R []) (R z):=by
    intro d
    have le : (R []∪R z).card≤4:=by rw [card_union_of_disjoint d,rc,rc]
    have b:=lv 2 _ le (fun w wl => cover (lc _) d (crossed w [] (by simp;omega)) (crossed w z (by omega)))
    omega
  let U' (E : Edge) := ∃ w : List A,cost p w+(K+L₀)≤W ∧ L w=E
  let V' (E : Edge) := ∃ w : List A,cost p w+(K+L₀)≤W ∧ R w=E
  have extendU (E : Edge) (h : U E) : U' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have extendV (E : Edge) (h : V E) : V' E:=by obtain ⟨w,wl,eq⟩:=h;exact ⟨w,by omega,eq⟩
  have uc' (E : Edge) (h : U' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact lc w
  have vc' (E : Edge) (h : V' E) : E.card=2:=by obtain ⟨w,_,rfl⟩:=h;exact rc w
  have ud' : ∃ E G,U' E ∧ U' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=ud;exact ⟨E,G,extendU _ e,extendU _ g,d⟩
  have vd' : ∃ E G,V' E ∧ V' G ∧ Disjoint E G:=by
    obtain ⟨E,G,e,g,d⟩:=vd;exact ⟨E,G,extendV _ e,extendV _ g,d⟩
  have crossL (E G : Edge) (e : U' E) (g : V G) : ¬Disjoint E G:=by
    obtain ⟨a,al,rfl⟩:=e
    obtain ⟨b,bl,rfl⟩:=g
    exact crossed a b (by omega)
  have crossR (E G : Edge) (e : U E) (g : V' G) : ¬Disjoint E G:=by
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
  have front (w : List A) (wl : cost p w≤K) (b : A) (pb : p b+2*K+L₀≤W) : U' (push b.val (L w)):=by
    refine ⟨w++[b],by simp;omega,?_⟩
    simp [push,L,image_image,DFA.evalFrom_of_append,Function.comp_def,D,action]
  have rev (w : List A) (wl : cost p w≤K) (b : A) (pb : p b+2*K+L₀≤W) : V' (back b (R w)):=
    ⟨b::w,by simp;omega,pre_cons _ _ _ _⟩
  have re (b : A) (E : Edge) : back b (push b.val E)=E:=by simp [back,push,image_image,Function.comp_def]
  have keep (b : A) (pb : p b+2*K+L₀≤W) : push b.val T=T:=by
    have revT : V' (back b T):=by
      rcases tf with h|h <;> rw [h]
      · exact rev _ (by simp) b pb
      · exact rev _ vl b pb
    have ne : push b.val (L [])≠push b.val (L u):=by
      intro h
      exact ue ((re b _).symm.trans ((congrArg (back b) h).trans (re b _)))
    have meet : ¬Disjoint (push b.val (L [])) (push b.val (L u)):=by
      obtain ⟨z,za,zb⟩:=not_disjoint_iff.mp (um u ul)
      exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem b.val za,mem_image_of_mem b.val zb⟩
    obtain ⟨Z,zh,_,one⟩:=center uc' vc ud' vd crossL (front [] (by simp) b pb)
      (front u ul b pb) ne meet hv hv' ve (vm v vl)
    have key:=one _ (extendU _ th) ft
    rw [←key] at zh
    have land : U (back b T):=by
      rcases zh with h|h
      · rw [h,re];exact hu
      · rw [h,re];exact hu'
    have fixed:=uniq _ land revT
    exact back_inj b (by rw [re,fixed])
  have proper : T≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  have less : W<3*K+L₀:=by
    by_contra! high
    obtain ⟨x,hx,b,out⟩:=full_can_leave (action A) reach T (card_pos.mp (by omega)) proper
    exact out (keep b (by have := fp b;omega) ▸ (show (action A).step x b∈push b.val T from mem_image_of_mem _ hx))
  have cheapKeep (b : A) (bc : cheap b) : push b.val T=T:=keep b (by have :=cp b bc;omega)
  have st : Stable (action A) cheap T := fun i hi b bc =>
    (cheapKeep b bc) ▸ (show (action A).step i b∈push b.val T from mem_image_of_mem _ hi)
  have eqL : L []=H:=by simp [L]
  have eqR : R []=F:=pre_nil A F
  have interH : ¬Disjoint H T:=eqL ▸ crossL _ _ (extendU _ hu) ft
  have interF : ¬Disjoint F T:=by rw [←eqR];exact fun d => crossL _ _ (extendU _ th) hv d.symm
  have sh : Stable (action A) cheap H:=by
    intro i hi b bc
    by_cases same : L []=L [b]
    · have fixed : push b.val H=H:=by simpa [push,L,D,action] using same.symm
      exact fixed ▸ (show (action A).step i b∈push b.val H from mem_image_of_mem _ hi)
    have bl : cost p [b]≤K:=by simp;exact fp b
    obtain ⟨Z,hz,_,one⟩:=center uc vc' ud vd' crossR hu ⟨[b],by omega,rfl⟩ same (um _ bl)
      (extendV _ hv) (extendV _ hv') ve (vm _ vl)
    rw [←one _ th (extendV _ ft)] at hz
    have ht' : H=T:=by
      rcases hz with h|h
      · exact eqL.symm.trans h.symm
      · have key : push b.val H=T:=by rw [h];simp [push,L,D,action]
        exact (re b H).symm.trans ((congrArg (back b) (key.trans (cheapKeep b bc).symm)).trans (re b T))
    rw [ht'] at hi ⊢
    exact st _ hi b bc
  have sf : Stable (action A) cheap F:=by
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
      · have key : back b F=T:=by rw [h];simp [R,pre_cons]
        apply back_inj b
        rw [key];exact ((congrArg (back b) (cheapKeep b bc)).symm.trans (re b T)).symm
    rw [ft'] at hi ⊢
    exact st _ hi b bc
  exact ⟨less,(sameStable cheap chain H T holes tc interH sh st).trans
    (sameStable cheap chain F T forbid tc interF sf st).symm,sf⟩


theorem alternative {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2) :
    (∃ w : List A,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F) ∨
      (H=F ∧ Stable (action A) cheap F) := by
  classical
  by_cases hit : ∃ w : List A,cost p w≤2*(K+L₀) ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F
  · exact Or.inl hit
  push Not at hit
  exact Or.inr (forced p cheap L₀ K lk cp fp reach chain H F holes forbid _ le_rfl hit).2

theorem universal {A : Set Perm} (p : A→ℕ) (cheap : A→Prop)
    (L₀ K : ℕ) (lk : L₀≤K) (cp : ∀ b,cheap b → p b≤L₀) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
        Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (H F : Edge) (holes : H.card=2) (forbid : F.card=2) :
    ∃ w : List A,cost p w≤3*K+L₀ ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F := by
  classical
  by_contra! fail
  exact (lt_irrefl _) (forced p cheap L₀ K lk cp fp reach chain H F holes forbid _ (by omega) fail).1

end LongReturns.FourMoves

/- Route for a prescribed merging pair. Two-hole avoidance is priced
separately from the three-label tail. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth ColorBall
open ChromaticFive PoolBalls AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

def Avoid (A : Set Perm) (p : A → ℕ) (B : ℕ) (F : Edge) := ∀ H : Edge,H.card=2 →
    ∃ w : List A,cost p w≤B ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F

theorem shorten {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L V : ℕ)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (avoid : Avoid A p V {x,y}) (R : Finset I) (size : R.card=5 ∨ R.card=4) :
    ∃ (t : List α) (T : Finset I), t.length≤(if R.card=5 then L else V)+h.length ∧
      T.card<R.card ∧ ∀ i∈R, ∃ j∈T,M.evalFrom (e i) t=e j := by
  classical
  let F : Finset I := {x,y}
  have ff : F.card=2 := card_pair xy
  obtain ⟨v,vl,safe⟩ : ∃ v : List A, cost p v≤(if R.card=5 then L else V) ∧
      Disjoint (Rᶜ.image (fun i => (action A).evalFrom i v)) F := by
    rcases size with five|four
    · have one : Rᶜ.card=1 := by rw [card_compl,five];rfl
      obtain ⟨i,eq⟩ := card_eq_one.mp one
      obtain ⟨v,vl,out⟩ := single i F ff
      exact ⟨v,by simpa [five] using vl,by simpa [eq] using out⟩
    · have twoCard : Rᶜ.card=2 := by rw [card_compl,four];rfl
      obtain ⟨v,vl,safe⟩ := avoid Rᶜ twoCard
      exact ⟨v,by simpa [four] using vl,safe⟩
  obtain ⟨perm,hp⟩ := eval_perm A v
  obtain ⟨u,ul,act⟩ := raw v
  let V := R.image perm
  have covers (i : I) (hi : i∈F) : i∈V := by
    apply mem_image.mpr
    refine ⟨perm.symm i,?_,perm.apply_symm_apply _⟩
    by_contra out
    exact disjoint_left.mp safe (mem_image.mpr ⟨perm.symm i,mem_compl.mpr out,by rw [hp,perm.apply_symm_apply]⟩) hi
  have loss : (V.image s).card<V.card := by
    apply lt_of_le_of_ne card_image_le
    intro eq
    have inj := injOn_of_card_image_eq eq
    exact xy (inj (covers _ (by simp [F])) (covers _ (by simp [F])) hit)
  have rv : V.card=R.card := card_image_of_injective _ perm.injective
  refine ⟨u++h,V.image s,?_,by omega,?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add_right (ul.trans vl) _
  · intro i hi
    refine ⟨s (perm i),mem_image_of_mem _ (mem_image_of_mem _ hi),?_⟩
    rw [DFA.evalFrom_of_append,act,hp,gate]


theorem compress {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (p : A → ℕ) (L Z : ℕ)
    (single : ∀ (i : I) (F : Finset I), F.card=2 → ∃ v : List A,cost p v≤L ∧ (action A).evalFrom i v∉F)
    (raw : ∀ w : List A, ∃ t : List α, t.length≤cost p w ∧
      ∀ i, M.evalFrom (e i) t=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i, M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y) (avoid : Avoid A p Z {x,y}) (R : Finset I) (size : R.card≤5) :
    ∃ (t : List α) (T : Finset I), t.length≤L+Z+2*h.length ∧ T.card≤3 ∧
      ∀ i∈R, ∃ j∈T, M.evalFrom (e i) t=e j := by
  have low (V : Finset I) (hV : V.card≤4) : ∃ (u : List α) (W : Finset I),
      u.length≤Z+h.length ∧ W.card≤3 ∧ ∀ i∈V,∃ j∈W, M.evalFrom (e i) u=e j := by
    by_cases H : V.card≤3
    · exact ⟨[],V,by simp,H,fun i hi => ⟨i,hi,rfl⟩⟩
    have four : V.card=4 := by omega
    obtain ⟨u,W,b,sz,act⟩ := shorten M e A p L Z single raw h s gate x y xy hit avoid V (Or.inr four)
    exact ⟨u,W,by simpa [four] using b,by omega,act⟩
  by_cases hR : R.card≤4
  · obtain ⟨u,W,b,v,act⟩ := low R hR
    exact ⟨u,W,by omega,v,act⟩
  have five : R.card=5 := by omega
  obtain ⟨u,V,b,sz,act⟩ := shorten M e A p L Z single raw h s gate x y xy hit avoid R (Or.inl five)
  obtain ⟨l,W,c,ws,last⟩ := low V (by omega)
  refine ⟨u++l,W,?_,ws,?_⟩
  · simp only [five,if_true] at b;rw [List.length_append];omega
  · intro i hi
    obtain ⟨j,hj,hr⟩ := act i hi
    obtain ⟨k,hk,hl⟩ := last j hj
    exact ⟨k,hk,by rw [DFA.evalFrom_of_append,hr,hl]⟩

theorem pairKernel (A : Set Perm) (p : A → ℕ) (B v : ℕ)
    (four : Growth (action A) p v 4) (room : v≤B) (K : Edge) (kk : K.card=2) (esc : Avoid A p B K) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p B K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply ColorBall.cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := esc Tᶜ cc
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩



set_option maxHeartbeats 1000000 in
theorem target {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (n : Fintype.card Q=13)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v))
    (x y : I) (ne : x≠y) (hit : row M e c v x=row M e c v y)
    (W₀ W : ℕ) (hw : (k+1)+3*(l+1)≤W)
    (pass : ∀ p : generator M e c k → ℕ,
      (∀ i j,∃ u : List (generator M e c k),(action _).evalFrom i u=j) →
      (∀ b,p b≤k+1) → (∀ b,b.val∈generator M e c l → p b≤l+1) →
      Avoid (generator M e c k) p W₀ {x,y} ∧
      (Avoid (generator M e c k) p W {x,y} ∨
        ∀ T : Edge,T.card=3 → ∃ w : List (generator M e c k),cost p w≤W+11 ∧ pre _ {x,y} w⊆T)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+2*(k+1)+2*(l+1)+W₀+2*W+3*13 := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  change s x=s y at hit
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨preCost,cases⟩:=pass price move maxprice cp
  let R:=univ.image s
  have smallR : R.card≤5:=by
    have up:=R.card_le_univ
    by_contra! high
    have eq : R.card=(univ : Edge).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Edge)))
  have single : SingleHoleExit.Escapes price ((k+1)+(l+1)):=by
    simpa using SingleHoleExit.of_growth price _ (grow 1)
  obtain ⟨t,T,tl,tc,lands⟩:=compress M e A price _ W₀ single raw h s gate x y ne hit preCost R smallR
  let u:=a::(h++t)
  have three : PairIn M 3 (1+11+W+h.length):=by
    rcases cases with small|sweep
    · obtain ⟨color,_,tight⟩ := pairKernel A price W ((k+1)+3*(l+1))
        (grow 3) hw {x,y} (card_pair ne) small
      have easy (i j : I) (eq : color i=color j) : Cheap M (W+h.length) (e i) (e j) := by
        rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
        · exact Cheap.refl _ _ _
        obtain ⟨r,rl,act⟩ := raw w
        have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
          have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
          rw [DFA.evalFrom_of_append,act,gate]
          rcases mem_insert.mp mem with one|two
          · rw [one,hit]
          · rw [mem_singleton.mp two]
        exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
          (same i (by simp)).trans (same j (by simp)).symm⟩
      have b:=ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
      intro r inj
      obtain ⟨i,j,d,w,wl,eff⟩:=b r inj
      simp [n] at wl
      exact ⟨i,j,d,w,by omega,eff⟩
    · intro r _
      let g (i : Fin 3) := c (r i)
      by_cases inj : Function.Injective g
      swap
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i,j,eq,d⟩:=inj
        exact ⟨i,j,d,[a],by simp;omega,by simp [entry,show c (r i)=c (r j) from eq]⟩
      have card : (univ.image g).card=3:=by simp [card_image_of_injective _ inj]
      obtain ⟨w,wl,sub⟩:=sweep _ card
      obtain ⟨b,bl,eff⟩:=raw w
      obtain ⟨f,hf⟩:=eval_perm A w
      have get (q : I) (hq : q∈({x,y}:Edge)) :
          ∃ i : Fin 3,(action A).evalFrom (g i) w=q:=by
        have mem : f.symm q∈pre A {x,y} w:=(mem_pre _ _ _ _).mpr (by rw [hf,f.apply_symm_apply];exact hq)
        obtain ⟨i,_,eq⟩:=mem_image.mp (sub mem)
        exact ⟨i,by rw [eq,hf,f.apply_symm_apply]⟩
      obtain ⟨i,ix⟩:=get x (by simp)
      obtain ⟨j,jy⟩:=get y (by simp)
      have d : i≠j:=by intro eq;subst j;exact ne (ix.symm.trans jy)
      refine ⟨i,j,d,a::(b++h),by simp;omega,?_⟩
      have ev (z : Fin 3) : M.evalFrom (r z) (a::(b++h))=e (s ((action A).evalFrom (g z) w)):=by
        rw [DFA.evalFrom_cons,entry,DFA.evalFrom_of_append,eff,gate]
      rw [ev,ev,ix,jy,hit]
  obtain ⟨col,ok⟩ := SixOdd.bySpread M e _ (weightedSpread M e A price _ (grow 1) raw) _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands (s (c r)) (mem_image_of_mem _ (mem_univ _))
      exact mem_image.mpr ⟨i,hi,by simpa [u,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [n] at zl wl; simp only [u,List.length_append,List.length_cons];simp [h] at tl zl wl ⊢;omega⟩





end LongReturns.FourMoves

/- A stubborn two-point block forces fast compression on triples. -/
namespace LongReturns.TightPair
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth
variable {A : Set Perm} (p : A → ℕ) (F : Edge)

def Hard (b : ℕ) (T : Edge) : Prop :=
  ∀ w : List A, cost p w ≤ b → ¬ pre A F w ⊆ T

theorem left {B b : ℕ} {T : Edge} (hard : Hard p F B T) (g : A) (le : p g + b ≤ B) :
    Hard p F b (push g.val T) := by
  intro w wl sub
  apply hard (g::w) (by simp only [cost_cons];omega)
  rw [pre_cons]
  intro i hi
  have h : g.val i ∈ pre A F w := by simpa [back,mem_push] using hi
  simpa using (mem_push _ _ _).mp (sub h)

theorem avoid_iff (w : List A) :
    Disjoint (F.image (fun i => (action A).evalFrom i w)) F ↔ Disjoint F (pre A F w) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h i hi mem
    exact h (mem_image_of_mem _ hi) ((mem_pre _ _ _ _).mp mem)
  · intro h i hi mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h hj ((mem_pre _ _ _ _).mpr mem)

def Stuck : Prop :=
  ∀ w : List A, cost p w ≤ 14 → ¬ Disjoint (F.image (fun i => (action A).evalFrom i w)) F

theorem opposite (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4)
    {R S : Edge} (r : Hard p F 14 R) (s : Hard p F 14 S)
    (rc : R.card=3) (sc : S.card=3) (cover : F ⊆ R ∪ S) : S=Rᶜ := by
  have dis : Disjoint R S := by
    by_contra fail
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp fail
    have cf : Fᶜ.card=4 := by rw [card_compl,Fintype.card_fin,sizeF]
    have prop : Fᶜ≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at cf;omega
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤14 ∧ i∈pre A F w := by
      by_contra! bad
      have b:=grow {i} Fᶜ (by simp) prop (by
        intro z hz u ul
        have iz : z=i := mem_singleton.mp hz
        exact mem_compl.mpr (fun h => bad u ul ((mem_pre _ _ _ _).mpr (iz ▸ h))))
      rw [card_singleton,cf] at b
      omega
    obtain ⟨j,hjF,hj'⟩ := not_disjoint_iff.mp (fun h => stuck w wl ((avoid_iff F w).mpr h))
    by_cases eq : i=j
    · have mem : i∈F := eq.symm ▸ hjF
      have non : ¬ F⊆R := by simpa using r [] (by simp)
      have non' : ¬ F⊆S := by simpa using s [] (by simp)
      obtain ⟨x,y,_,f⟩ := card_eq_two.mp sizeF
      rw [f] at mem cover non non'
      simp only [mem_insert,mem_singleton,insert_subset_iff,singleton_subset_iff,mem_union] at mem cover non non'
      rcases mem with rfl | rfl <;> tauto
    have pair : pre A F w = {i,j} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hit,hj'])
      rw [card_pair eq,EdgeOrbitSix.size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩),sizeF]
    rcases mem_union.mp (cover hjF) with h|h
    · exact r w wl (by rw [pair];simp [insert_subset_iff,hi,h])
    · exact s w wl (by rw [pair];simp [insert_subset_iff,hj,h])
  exact eq_of_subset_of_card_le (fun _ h => mem_compl.mpr (disjoint_right.mp dis h))
    (by rw [card_compl,Fintype.card_fin,sc,rc])

theorem weaker {T : Edge} {B b : ℕ} (h : Hard p F B T) (le : b≤B) :
    Hard p F b T := fun w wl => h w (wl.trans le)

theorem push_compl (g : Perm) (U : Edge) : push g Uᶜ = (push g U)ᶜ := by
  ext
  simp only [mem_push,mem_compl]

theorem divides (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4) {U : Edge}
    (uc : U.card=3) (u : Hard p F 19 U) (v : Hard p F 19 Uᶜ)
    (g : A) (gl : p g ≤ 5) : push g.val U=U ∨ push g.val U=Uᶜ := by
  have vc : Uᶜ.card=3 := by rw [card_compl,Fintype.card_fin,uc]
  let V := push g.val U
  have vh : Hard p F 14 V := left p F u g (by omega)
  have cv : Hard p F 14 Vᶜ := by rw [show Vᶜ=push g.val Uᶜ from (push_compl _ _).symm];exact left p F v g (by omega)
  have pick (X : Edge) (h : Hard p F 14 X) : ¬ F ⊆ X := by simpa using h [] (by simp)
  have a := pick U (weaker _ _ u (by decide))
  have b := pick Uᶜ (weaker _ _ v (by decide))
  have c := pick Vᶜ cv
  have split : F ⊆ U ∪ V ∨ F ⊆ Uᶜ ∪ V := by
    obtain ⟨x,y,_,f⟩ := card_eq_two.mp sizeF
    rw [f] at a b c ⊢
    simp only [insert_subset_iff,singleton_subset_iff,mem_union,mem_compl] at a b c ⊢
    tauto
  have sz : V.card=3 := (push_card _ _).trans uc
  rcases split with h|h
  · exact Or.inr (opposite p F sizeF stuck grow (weaker _ _ u (by decide)) vh uc sz h)
  · exact Or.inl (by simpa using opposite p F sizeF stuck grow (weaker _ _ v (by decide)) vh vc sz h)


variable (cheap : A → Prop)
def Chain : Prop :=
  ∀ X Y : Edge, X.Nonempty → X ⊂ Y → Y ≠ univ →
    Stable (action A) cheap X → Stable (action A) cheap Y → False

theorem touch (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4)
    (reach : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
    (cp : ∀ g, cheap g → p g≤3) (fp : ∀ g,p g≤5)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    {T : Edge} (tc : T.card=3) (hard : Hard p F 25 T) (meet : ¬Disjoint T F) : False := by
  classical
  have proper : F≠univ := by intro e;rw [e,card_univ,Fintype.card_fin] at sizeF;omega
  obtain ⟨a,at',af⟩ := not_disjoint_iff.mp meet
  obtain ⟨g,cg,ga⟩ : ∃ g : A,cheap g ∧ g.val a ≠ a := by
    by_contra! fixed
    refine chain {a} F (by simp) ⟨singleton_subset_iff.mpr af,?_⟩ proper ?_ stable
    swap
    · intro i hi b hb
      rw [mem_singleton.mp hi]
      exact mem_singleton.mpr (fixed b hb)
    · intro sub
      have h := card_le_card (show F⊆{a} from sub)
      rw [sizeF,card_singleton] at h
      omega
  have ag : F={a,g.val a} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,af,show g.val a∈F from stable a af g cg])
    rw [card_pair (Ne.symm ga),sizeF]
  have swap : g.val (g.val a)=a := by
    have h : g.val (g.val a)∈F := stable _ (stable a af g cg) g cg
    rw [ag,mem_insert,mem_singleton] at h
    exact h.resolve_right (fun e => ga (g.val.injective e))
  have sat : Hard p F 19 (push g.val T) := left p F hard g (by have := cp g cg;omega)
  have eqT : push g.val T=Tᶜ := by
    apply opposite p F sizeF stuck grow (weaker _ _ hard (by decide)) (weaker _ _ sat (by decide))
      tc ((push_card _ _).trans tc)
    rw [ag]
    exact insert_subset (mem_union_left _ at') (singleton_subset_iff.mpr
      (mem_union_right _ (mem_image_of_mem g.val at')))
  rw [eqT] at sat
  have separates (b : A) (i j : I) :
      (b.val i∈T ↔ b.val j∈T) ↔ (i∈T ↔ j∈T) := by
    have act (z : I) : b.val z∈push b.val T ↔ z∈T := by simp [mem_push]
    have h:=act i
    have h':=act j
    rcases divides p F sizeF stuck grow tc (weaker _ _ hard (by decide)) sat b (fp _) with eq | eq
    · rw [eq] at h h'
      rw [h,h']
    · rw [eq,mem_compl] at h h'
      tauto
  have split (i j : I) (hi : i∈F) (hj : j∈F) (e : i∈T ↔ j∈T) : i=j := by
    have h : g.val a∉T := mem_compl.mp (eqT ▸ (show g.val a∈push g.val T from mem_image_of_mem g.val at'))
    rw [ag,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto
  obtain ⟨x,xf,z,out⟩:=full_can_leave (action A) reach F (card_pos.mp (by omega)) proper
  change z.val x ∉ F at out
  obtain ⟨y,xy,f⟩ : ∃ y,x≠y ∧ F={x,y} := by
    have h:=xf
    rw [ag,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,Ne.symm ga,ag⟩
    · exact ⟨_,ga,by rw [Finset.pair_comm];exact ag⟩
  have yf : y∈F := by rw [f];simp
  have zy : z.val y∈F := by
    obtain ⟨r,hr,rf⟩:=not_disjoint_iff.mp (stuck [z] (by simpa using (fp z).trans (show 5≤14 by decide)))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
    change z.val i ∈F at rf
    rw [f,mem_insert,mem_singleton] at hi
    rw [hi.resolve_left (fun e => out (e ▸ rf))] at rf
    exact rf
  have reflect (i : I) (h : g.val i∈F) : i∈F := by
    rw [ag,mem_insert,mem_singleton] at h ⊢
    exact h.elim (fun e => Or.inr (g.val.injective (e.trans swap.symm))) (fun e => Or.inl (g.val.injective e))
  obtain ⟨w,wl,hit,esc,sep⟩ : ∃ w : List A,cost p w ≤ 3 ∧
      (action A).evalFrom (z.val y) w=x ∧ (action A).evalFrom (z.val x) w ∉ F ∧
      (((action A).evalFrom (z.val x) w∈T ↔ (action A).evalFrom (z.val y) w∈T) ↔
        (z.val x∈T ↔ z.val y∈T)) := by
    by_cases e : z.val y=x
    · exact ⟨[],by simp,e,out,Iff.rfl⟩
    have h : g.val (z.val y)=x := by
      rw [ag,mem_insert,mem_singleton] at zy xf
      rcases xf with e1|e1 <;> rcases zy with e2|e2 <;> rw [e1,e2] at e ⊢ <;> first | exact swap | rfl | contradiction
    exact ⟨[g],by simpa using cp g cg,h,fun r => out (reflect _ r),separates g _ _⟩
  let t := (action A).evalFrom (z.val x) w
  have diff : ¬(t∈T ↔ x∈T) := by
    rw [hit,separates] at sep
    exact fun h => xy (split _ _ xf yf (sep.mp h))
  have along : t∈T ↔ y∈T := by
    have other : ¬(x∈T ↔ y∈T) := fun h => xy (split _ _ xf yf h)
    tauto
  have endt : z.val t ∉ F := fun h =>
    esc (show t∈F from (z.val.injective (split _ _ h zy ((separates z t y).mpr along))).symm ▸ yf)
  apply stuck (z::(w++[z])) (by simp only [cost_cons,cost_append,cost_nil];have := fp z;omega)
  apply disjoint_left.mpr
  intro r hr rf
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
  rw [DFA.evalFrom_cons,DFA.evalFrom_of_append] at rf
  change z.val ((action A).evalFrom (z.val i) w)∈F at rf
  rw [f,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact endt rf
  · rw [hit] at rf;exact out rf


theorem outside (sizeF : F.card=2)
    (cp : ∀ g,cheap g → p g≤3)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    {T : Edge} (tc : T.card=3) (dis : Disjoint T F)
    (one : ∃ w : List A,cost p w ≤ 19 ∧ Disjoint (F.image (fun i => (action A).evalFrom i w)) F) :
    ∃ w : List A,cost p w ≤ 25 ∧ pre A F w ⊆ T := by
  classical
  obtain ⟨w,wl,d⟩ := one
  let E := pre A F w
  have ef : Disjoint F E := (avoid_iff F w).mp d
  have ec : E.card=2 := (EdgeOrbitSix.size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans sizeF
  have tf : F ⊆ Tᶜ := fun _ h => mem_compl.mpr (disjoint_right.mp dis h)
  have tc' : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  obtain ⟨i,hi,hf⟩ : ∃ i,i∈Tᶜ ∧ i∉F := by
    by_contra! sub
    have l := card_le_card (show Tᶜ⊆F from sub)
    omega
  have desc : Tᶜ=insert i F := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hi tf) (by rw [card_insert_of_notMem hf];omega)
  have step (U : Edge) (uc : U.card≤2) (ne : U.Nonempty) (df : Disjoint F U) :
      ∃ j∈U,∃ b : A,cheap b ∧ b.val j∉U := by
    by_contra! keep
    have tot : (F∪U).card=F.card+U.card := card_union_of_disjoint df
    have lt : F ⊂ F∪U := by
      refine ⟨subset_union_left,?_⟩
      obtain ⟨y,hy⟩:=ne
      exact fun sub => disjoint_right.mp df hy (sub (mem_union_right _ hy))
    apply chain F _ (card_pos.mp (by omega)) lt (by
      intro eq;rw [eq,card_univ,Fintype.card_fin] at tot;omega) stable
    intro j hj b hb
    rcases mem_union.mp hj with h|h
    · exact mem_union_left _ (stable j h b hb)
    · exact mem_union_right _ (keep j h b hb)
  have exit : ∃ v : List A, cost p v ≤ 6 ∧ (action A).evalFrom i v ∉ E ∧
      ∀ x∈F,(action A).evalFrom x v ∈ F := by
    by_cases ie : i∈E
    swap
    · exact ⟨[],by simp,ie,fun _ h => h⟩
    obtain ⟨j,hj,b,cb,out⟩ := step {i} (by simp) (by simp)
      (disjoint_right.mpr (by simpa using hf))
    rw [mem_singleton.mp hj,mem_singleton] at out
    by_cases bi : b.val i∈E
    swap
    · exact ⟨[b],by simpa using (cp b cb).trans (show 3≤6 by decide),bi,fun x h => stable x h b cb⟩
    have eq : E={b.val i,i} := by
      symm
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff,bi,ie]) (by rw [ec,card_pair out])
    obtain ⟨j,hj,c,cc,out'⟩ := step E ec.le ⟨_,ie⟩ ef
    rw [eq,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ⟨[b,c],by simp only [cost_cons,cost_nil];have:=cp b cb;have:=cp c cc;omega,
        out',fun x h => stable _ (stable x h b cb) c cc⟩
    · exact ⟨[c],by simpa using (cp c cc).trans (show 3≤6 by decide),out',fun x h => stable x h c cc⟩
  obtain ⟨u,ul,esc,keep⟩:=exit
  refine ⟨u++w,by rw [cost_append];omega,?_⟩
  intro j hj
  have h : (action A).evalFrom j u ∈ E := (mem_pre _ _ _ _).mpr (by
    rw [←DFA.evalFrom_of_append]
    exact (mem_pre _ _ _ _).mp hj)
  by_contra miss
  have bad : j∈Tᶜ := mem_compl.mpr miss
  rw [desc,mem_insert] at bad
  exact bad.elim (fun e => esc (e ▸ h)) (fun f => disjoint_left.mp ef (keep _ f) h)

theorem triples (sizeF : F.card=2) (stuck : Stuck p F)
    (reach : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
    (cp : ∀ g, cheap g → p g≤3) (fp : ∀ g,p g≤5)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    (T : Edge) (tc : T.card=3) : ∃ w : List A,cost p w ≤ 25 ∧ pre A F w ⊆ T := by
  have grow := WeightedBallGrowth.grow (action A) p cheap 3 5 (by decide) cp fp reach chain
  by_cases d : Disjoint T F
  · exact outside p F cheap sizeF cp chain stable tc d
      (WeightedHoleEscape.moves p 8 11 (grow 1) (grow 2) F F sizeF sizeF)
  by_contra! hard
  exact touch p F cheap sizeF stuck (grow 3) reach cp fp chain stable tc hard d

end LongReturns.TightPair

/- Six images on thirteen states. The table need not specify a five-image
word, a difficult pair or any lower bound on short word ranks. -/
namespace LongReturns.ThirteenStrong
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth EdgeOrbitSix
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem late (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (n : Fintype.card Q=13) (l : ℕ) (le : 1≤l) (ul : l≤2)
    (chain : NoChain M e c l 4) (full : ThirteenOdd.Full M e c 4)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5*v.length+7*l+95 := by
  classical
  have coll : ∃ x y : I,x≠y ∧ row M e c v x=row M e c v y := by
    by_contra! ne
    exact bad (fun i j eq => by by_contra h;exact ne i j h eq)
  obtain ⟨x,y,xy,hit⟩ := coll
  let A := generator M e c 4
  let cheap (b : A) := b.val∈generator M e c l
  let F : Edge := {x,y}
  have ff : F.card=2 := card_pair xy
  have permit (p : A→ℕ) (move : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
      (fp : ∀ b,p b≤5) (cp : ∀ b,cheap b → p b≤l+1) :
      FourMoves.Avoid A p (3*5+(l+1)) F ∧
      (FourMoves.Avoid A p (2*(5+(l+1))) F ∨
        ∀ T : Edge,T.card=3 → ∃ w : List A,cost p w≤2*(5+(l+1))+11 ∧ pre _ F w⊆T) := by
    have obstruction := FourMoves.forced p cheap (l+1) 5 (by omega) cp fp move chain
    constructor
    · intro H hh
      by_contra! all
      have absurd := (obstruction H F hh ff (3*5+(l+1)) (by omega) all).1
      omega
    by_cases ok : FourMoves.Avoid A p (2*(5+(l+1))) F
    · exact Or.inl ok
    unfold FourMoves.Avoid at ok
    push Not at ok
    obtain ⟨H,hh,all⟩:=ok
    obtain ⟨_,rfl,stable⟩ := obstruction H F hh ff (2*(5+(l+1))) le_rfl all
    right
    intro T tc
    obtain ⟨w,wl,h⟩:=TightPair.triples p _ cheap ff (fun u hu => all u (by omega))
      move (fun b bc => (cp b bc).trans (by omega)) fp chain stable T tc
    exact ⟨w,by omega,h⟩
  obtain ⟨w,hw,wl⟩:=FourMoves.target M hs a e c entry n l 4 (by omega) chain full v bad x y xy hit
    (3*5+(l+1)) (2*(5+(l+1))) (by omega) permit
  exact ⟨w,hw,by omega⟩

theorem strong (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases p3 : ∀ u : List α,u.length≤3 → Function.Injective (row M e c u)
  swap
  · push Not at p3
    obtain ⟨u,ul,bad⟩ := p3
    obtain ⟨w,hw,wl⟩ := EarlyThirteen.bound M hs n reach a rank e c ei onto entry u ul bad
    exact ⟨w,hw,by omega⟩
  by_cases p4 : ∀ u : List α,u.length≤4 → Function.Injective (row M e c u)
  swap
  · push Not at p4
    obtain ⟨u,ul,bad⟩ := p4
    exact FourPool.four M hs a n reach e c ei onto entry p3 rank u ul bad
  have f4 : ThirteenOdd.Full M e c 4 := full_orbit M reach a e c ei entry 4 (by omega) p4
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have close : v.length≤8 := by simp [n] at vl;omega
  by_cases p7 : ∀ u : List α,u.length≤7 → Function.Injective (row M e c u)
  · have chain := LateSix.noChain M reach e c onto 1 4 7 (by decide) (by decide)
      (by omega) p7 ⟨v,bad⟩
    obtain ⟨w,hw,wl⟩:=late M hs a e c entry n 1 le_rfl (by decide) chain f4 v bad
    exact ⟨w,hw,by omega⟩
  push Not at p7
  obtain ⟨u,ul,loss⟩:=p7
  by_cases f3 : ThirteenOdd.Full M e c 3
  · by_cases p6 : ∀ t : List α,t.length≤6 → Function.Injective (row M e c t)
    · have chain := LateSix.noChain M reach e c onto 2 3 6 (by decide) (by decide)
        (by omega) p6 ⟨u,loss⟩
      obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 2 3 (by decide) chain f3 u loss
      exact ⟨w,hw,by omega⟩
    push Not at p6
    obtain ⟨t,tl,col⟩ := p6
    obtain ⟨w,hw,wl⟩ := FourMoves.fullThree M hs a e c entry n f3 t col tl
    exact ⟨w,hw,by omega⟩
  have chain := TwoPoolInheritance.inherit M reach e c ei onto 2 3 4
    (by decide) (by decide) (by omega) p4 f3
  obtain ⟨w,hw,wl⟩ := late M hs a e c entry n 2 (by decide) le_rfl chain f4 u loss
  exact ⟨w,hw,by omega⟩

end LongReturns.ThirteenStrong

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro α Q inst dec M n hs reach _ _ _ a rank _ _ _
  rw [n]
  exact LongReturns.ThirteenStrong.strong M hs a rank n reach
