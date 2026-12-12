import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Fourteen states, six images and the last two colors

This proof uses the original raw cost of every step. Short ball and
short exit arguments come from the rank-five R3 reduction including
the exit proof by @neiam00. The priced kernel routes are based on
cerny-proof-notes by @wzcxykcywl233. The last two colors use an odd
cycle obstruction on six vertices transported along the actual returns.
-/
namespace FourteenProof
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

/- Four-letter middle words returning to a six-point image in fourteen states. -/
namespace Window14
open Finset ChromaticFive PoolRows TwoPoolPartition
abbrev J := Fin 6
variable {α Q : Type*}

/-- A missing incident edge after three rounds forces a proper stable support. -/
theorem support (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
    (five : PairIn M 5 16)
    (dead : ¬∀ x : J,∃ y : J,x≠y ∧ Cheap M 28 (e x) (e y)) :
    ∃ S : Finset J,3≤S.card ∧ S≠univ ∧ Invar M e c 3 S ∧
      ∀ x y,x≠y → Cheap M 16 (e x) (e y) → x∈S := by
  classical
  let U (k : ℕ) := univ.filter fun x : J => ∃ y : J,x≠y ∧ Cheap M k (e x) (e y)
  have mem (k x) : x∈U k ↔ ∃ y : J,x≠y ∧ Cheap M k (e x) (e y) := by simp [U]
  have mono : Monotone U := by
    intro k l le i hi
    obtain ⟨j,ne,w,wl,h⟩ := (mem k i).mp hi
    exact (mem l i).mpr ⟨j,ne,w,wl.trans le,h⟩
  have two (x : J) : 2≤((U 16).erase x).card := by
    obtain ⟨i,j,ne,ed⟩ := five (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    have ij : x.succAbove i ≠ x.succAbove j := fun h => ne (Fin.succAbove_right_injective h)
    have sub : {x.succAbove i,x.succAbove j} ⊆ (U 16).erase x := by
      refine insert_subset_iff.mpr ⟨mem_erase.mpr ⟨Fin.succAbove_ne x i,?_⟩,singleton_subset_iff.mpr ?_⟩
      · exact (mem _ _).mpr ⟨_,ij,ed⟩
      · exact mem_erase.mpr ⟨Fin.succAbove_ne x j,(mem _ _).mpr ⟨_,ij.symm,ed.symm⟩⟩
    exact (card_pair ij) ▸ card_le_card sub
  have start : 3≤(U 16).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(U 16).card from lt_of_lt_of_le (by decide : 0<2)
      ((two 0).trans (card_le_card (erase_subset _ _))))
    have b := two x
    rw [card_erase_of_mem hx] at b
    omega
  have top : (U 28).card<6 := by
    have ne : U 28≠univ := fun h => dead (fun i => (mem _ _).mp (h ▸ mem_univ i))
    simpa [J] using card_lt_card (ssubset_of_subset_of_ne (subset_univ _) ne)
  have eq : ∃ k,16≤k ∧ k+4≤28 ∧ U k=U (k+4) := by
    by_contra! bad
    have step (k : ℕ) (lo : 16≤k) (hi : k+4≤28) : (U k).card < (U (k+4)).card :=
      card_lt_card (ssubset_of_subset_of_ne (mono (by omega)) (bad k lo hi))
    have b := step 16 (by decide) (by decide)
    have c' := step 20 (by decide) (by decide)
    have d := step 24 (by decide) (by decide)
    norm_num at b c' d
    omega
  obtain ⟨k,lo,hi,eq⟩ := eq
  have proper : U k≠univ := by
    have u := card_le_card (mono (show k≤28 by omega))
    intro h
    rw [h,card_univ,Fintype.card_fin] at u
    omega
  refine ⟨U k,start.trans (card_le_card (mono lo)),proper,?_,fun x y ne edge =>
    mono lo ((mem _ _).mpr ⟨y,ne,edge⟩)⟩
  intro v vl
  let r := row M e c v
  have inj : Function.Injective r := good v vl
  have back (i : J) (h : r i∈U k) : i∈U k := by
    obtain ⟨y,ne,w,wl,hw⟩ := (mem _ _).mp h
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj y
    have applyRow (b : J) : M.evalFrom (e b) (v++[a])=e (r b) := by
      simp [r,row,DFA.evalFrom_of_append,entry]
    rw [eq]
    refine (mem _ _).mpr ⟨j,fun same => ne (congrArg r same),(v++[a])++w,by simp;omega,?_⟩
    rw [DFA.evalFrom_of_append,applyRow,DFA.evalFrom_of_append,applyRow]
    exact hw
  have sub : U k⊆(U k).image r := by
    intro i h
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact mem_image.mpr ⟨j,back _ h,rfl⟩
  have same : U k=(U k).image r := eq_of_subset_of_card_le sub card_image_le
  exact fun i => ⟨back i,fun h => same.symm ▸ mem_image_of_mem r h⟩

end Window14

/- A two-step exit from a prescribed pair inside a proper stable block. -/
namespace Window14
open Finset PoolRows TwoPoolPartition
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

theorem eject (M : DFA α Q) (a : α) (e : Fin 6 → Q) (c : Q → Fin 6)
    (n : Fintype.card Q=14) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
    (S X : Finset (Fin 6)) (large : 3≤S.card) (proper : S≠univ) (stable : Invar M e c 3 S)
    (pair : X.card=2) (inside : X⊆S) (h : Fin 6) (hh : h∈X) :
    ∃ p : Equiv.Perm (Fin 6),Row M e p 7 ∧ p h∉X := by
  classical
  have upper : (pool c S).card≤S.card+5 := by
    have nn : Sᶜ.Nonempty := by
      by_contra! empty
      apply proper;simpa using congrArg (fun t : Finset (Fin 6) => tᶜ) empty
    have np : Sᶜ≠univ := by
      intro eq
      exact (mem_compl.mp (show h∈Sᶜ from eq ▸ mem_univ _)) (inside hh)
    have step := grow M reach e c ei onto Sᶜ nn np 3 (by intro v vl i;simp [stable v vl i])
    have diff : pool c Sᶜ=(pool c S)ᶜ := by ext x;simp [pool]
    rw [diff,card_compl,card_compl,Fintype.card_fin] at step
    omega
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
    exact no p (PhysicalCut.castRow M e c [a] entry v 6 (by omega))
  have force (k l : ℕ) (kl : k+l=5) (kle : k≤3) (lle : l≤3)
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
    rw [show k+[a].length+(l+[a].length)=7 by simp;omega] at hcost
    exact hcost
  have inc : X⊂S := ssubset_of_subset_of_ne inside (by intro eq;rw [eq] at pair;omega)
  have one : {h}⊂X := ssubset_of_subset_of_ne (singleton_subset_iff.mpr hh)
    (by intro eq;rw [←eq,card_singleton] at pair;omega)
  have nx : ¬Invar M e c 3 X := fun st =>
    no_split M reach e c ei onto 3 3 le_rfl S X ⟨h,hh⟩ inc proper stable st (by omega)
  have nh : ¬Invar M e c 3 {h} := fun st =>
    no_split M reach e c ei onto 3 3 le_rfl S {h} (singleton_nonempty h) (lt_trans one inc) proper stable st (by omega)
  have sx : Invar M e c 2 X := force 3 2 rfl (by decide) (by decide) nh
  have sh : Invar M e c 2 {h} := by by_contra neg;exact nx (force 2 3 rfl (by decide) (by decide) neg)
  have px : X≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at pair;omega
  have lower : X.card+2+2 ≤ (pool c X).card := by
    by_contra! bad
    exact no_split M reach e c ei onto 2 2 le_rfl X {h} (singleton_nonempty h) one px sx sh bad
  have non : (S\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inside).mp inc))
  have other : S\X≠univ := fun eq =>
    (mem_sdiff.mp (show h∈S\X from eq ▸ mem_univ _)).2 hh
  have bound := grow M reach e c ei onto (S\X) non other 2 (by
    intro v vl i
    simp only [mem_sdiff,stable v (by omega) i,sx v vl i])
  have part : pool c (S\X)=pool c S\pool c X := by ext x;simp [pool]
  have sub : pool c X ⊆ pool c S := by
    intro i hi;exact mem_filter.mpr ⟨mem_univ _,inside (mem_filter.mp hi).2⟩
  rw [part,card_sdiff_of_subset sub,card_sdiff_of_subset inside] at bound
  omega
end Window14



/- Exact square budget through the fourth middle layer at fourteen states. -/
namespace Window14
open Finset ChromaticFive PoolRows TwoPoolPartition DefectRow
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem narrow (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
  classical
  let s := row M e c v
  have card : (univ.image s).card≤5 := by
    have le := card_image_le (s:=univ) (f:=s)
    have ne : (univ.image s).card ≠ (univ : Finset J).card := by
      intro eq;exact bad (by simpa [s,Set.injOn_univ] using card_image_iff.mp eq)
    simp [J] at le ne
    omega
  have sub : (univ.image (fun q => M.evalFrom q (a::(v++[a]))))⊆(univ.image s).image e := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨s (c x),mem_image_of_mem _ (mem_univ _),?_⟩
    simp [s,row,DFA.evalFrom_of_append,entry]
  exact (card_le_card sub).trans (card_image_le.trans card)

theorem bound (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : J → Q) (c : Q → J) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤4) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
  classical
  by_cases good : ∀ u : List α,u.length≤3 → Function.Injective (row M e c u)
  swap
  · push Not at good
    obtain ⟨u,ul,fail⟩ := good
    obtain ⟨w,hw,b⟩ := SixPrice.reset M hs a rank _ (narrow M a e c entry u fail)
    simp only [List.length_cons,List.length_nil,List.length_append] at b
    exact ⟨w,hw,by omega⟩
  let t := a::(v++[a])
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := narrow M a e c entry v bad
  have tl : t.length=6 := by
    have t4 : ¬v.length≤3 := fun h => bad (good v h)
    simp [t];omega
  have end4 (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4)
      (zl : z.length≤18) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
    obtain ⟨w,hw,b⟩ := SixPrice.mixed M hs a rank t r5 z r4
    exact ⟨w,hw,by omega⟩
  obtain ⟨five,four,_⟩ := SixPrice.costs M hs a rank t r5
  rw [tl,n] at five four
  change PairIn M 5 16 at five
  change PairIn M 4 28 at four
  by_cases alive : ∀ x : J,∃ y : J,x≠y ∧ Cheap M 28 (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three : PairIn M 3 41 := by
      convert ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp using 1
      simp [n]
    obtain ⟨u,ul,ru⟩ := drop M 5 _ five _ r5
    have rz : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
      simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
    obtain ⟨w,hw,b⟩ := SixPrice.finish M hs (by omega) (t++u) rz _ _ four three
    exact ⟨w,hw,by rw [List.length_append] at b;omega⟩
  let s := row M e c v
  have sr : Row M e s 5 := PhysicalCut.castRow M e c [a] entry v 4 vl
  rcases GateBlockGeometry.classify s bad with low|proofG
  · obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry s 5 sr
    simp [J] at low
    exact end4 z (by omega) (by simp at zl;omega)
  let G := Classical.choice proofG
  obtain ⟨O,large,proper,stable,contains⟩ := support M a e c ei entry good five alive
  have inc : G.ker⊆O := by
    intro i hi
    have pos : 0<(G.ker.erase i).card := by rw [card_erase_of_mem hi,G.size];decide
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    obtain ⟨w,wl,act⟩ := sr
    exact contains i j ne.symm ⟨w,by omega,by rw [act,act,G.same i hi j mem]⟩
  have escape : ∃ p : Equiv.Perm J,Row M e p 7 ∧ p G.missed∉G.ker := by
    by_cases hm : G.missed∈G.ker
    · exact eject M a e c n reach ei onto entry good O G.ker large proper stable G.size inc G.missed hm
    · exact ⟨1,⟨[],by simp,fun _ => rfl⟩,hm⟩
  obtain ⟨p,pr,out⟩ := escape
  have sm := DefectRow.avoid s s G G p out
  obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ (PoolRows.comp (PoolRows.comp sr pr) sr)
  simp only [J,Fintype.card_fin] at sm
  change (univ.image (fun q => M.evalFrom q z)).card ≤ (univ.image (s ∘ p ∘ s)).card at rz
  exact end4 z (by omega) (by simpa using zl)
end Window14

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



theorem fourteen {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (p4 : ∀ w : List α,w.length≤4 → Function.Injective (row M e c w))
    (either : (∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ) ∨
      (∀ w : List α,w.length≤5 → Function.Injective (row M e c w))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤166 := by
  classical
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have close : v.length≤9 := by simp [n] at vl;omega
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ
  · by_cases p7 : ∀ w : List α,w.length≤7 → Function.Injective (row M e c w)
    · have chain := LateSix.noChain M reach e c onto 2 4 7 (by decide) (by decide)
        (by omega) p7 ⟨v,bad⟩
      obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 2 4 (by decide) chain full v bad
      exact ⟨w,hw,by omega⟩
    push Not at p7
    obtain ⟨s,sl,loss⟩ := p7
    have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 3 4 (by decide) (by omega) p4
    obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 3 4 (by decide) chain full s loss
    exact ⟨w,hw,by omega⟩
  have p5 := either.resolve_left full
  have full5 := full_orbit M reach a e c ei entry 5 (by omega) p5
  have chain := TwoPoolInheritance.inherit M reach e c ei onto 1 4 5 (by decide) (by decide)
    (by omega) p5 full
  obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 1 5 (by decide) chain full5 v bad
  exact ⟨w,hw,by omega⟩

end OddRoute


namespace Fourteen
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

/-- A non-transitive radius-four action can wait only one more layer.
When the fifth layer collides, either a four-image prefix costs at most
seventeen symbols or the two physical blocks give the entire reset. -/
theorem afterFour (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (four : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
  classical
  by_cases either : (∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ) ∨
      (∀ w : List α,w.length≤5 → Function.Injective (row M e c w))
  · obtain ⟨w,hw,wl⟩ := OddRoute.fourteen M hs a n reach e c ei onto entry four either
    exact ⟨w,hw,by omega⟩
  obtain ⟨full,five⟩ := not_or.mp either
  push Not at five
  obtain ⟨v,vl,bad⟩ := five
  have cut : BoundaryOutput.Result M 1 6 2 6 10 := by
    have z := SparseGate.boundary M reach e c ei onto [a] entry 1 4 4 (by decide) (by decide)
      (by simp [I,n]) (by simp [I,n]) (by simp [I,n]) four full v vl bad
    simpa [I,n] using z
  rcases cut with ⟨z,zr,zl⟩|⟨w,hw,one|two⟩
  · have hit := RankSixTwentyTwo.five_image M a e c entry v bad
    obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) _ hit z (by omega)
    simp [n] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

end Fourteen

namespace Fourteen
open Finset SixReturnMotion PoolBalls
theorem strong {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=14) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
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
  by_cases four : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)
  · exact afterFour M hs a n reach e c ei onto entry four
  push Not at four
  obtain ⟨v,vl,bad⟩ := four
  exact Window14.bound M hs a rank n reach e c ei onto entry v vl bad

end Fourteen

end FourteenProof

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro α Q inst dec M n hs reach _ _ _ a rank _ _ _
  rw [n]
  exact FourteenProof.Fourteen.strong M hs a rank n reach
