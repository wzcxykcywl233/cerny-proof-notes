import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

import Mathlib

/-!
# Original-word windows for the rank-six branch

The two small-state questions include the induced permutations on the
actual image. H3 concerns a six-state image with long first return time.
H4 is a cost estimate for two independent words with images of size at
most six and at most five. Together they settle the strongly connected case from 15 to
21 states, without using the exclusions of the parent. Based on the
rank-six sections of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset
/-- A rank-six letter and the absence of short rank-five words force an
actual permutation on the image. The bound is on the middle word only. -/
theorem returns {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (K : ℕ) (safe : ∀ u : List α,u.length≤K+2 → 6≤(univ.image (fun q => M.evalFrom q u)).card)
    (v : List α) (vl : v.length≤K) :
    Set.BijOn (fun q => M.evalFrom q (v++[a]))
      (↑(univ.image (fun q => M.step q a)) : Set Q)
      (↑(univ.image (fun q => M.step q a)) : Set Q) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let f (q : Q) := M.evalFrom q (v++[a])
  have sub : S.image f ⊆ S := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨M.evalFrom p v,mem_univ _,by simp [f,DFA.evalFrom_of_append]⟩
  have sz : S.card ≤ (S.image f).card := by
    have b := safe (a::(v++[a])) (by simp;omega)
    change S.card=6 at rank
    rw [rank]
    simpa only [S,f,image_image,Function.comp_def,DFA.evalFrom_cons] using b
  have eq := eq_of_subset_of_card_le sub sz
  change Set.BijOn f (↑S : Set Q) (↑S : Set Q)
  refine ⟨fun x hx => sub (mem_image_of_mem f hx),card_image_iff.mp (congrArg Finset.card eq),?_⟩
  intro y hy
  exact mem_image.mp (show y∈S.image f by rw [eq];exact hy)


def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    Fintype.card σ = 13 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (a : α) → (univ.image (fun q => M.step q a)).card = 6 →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ t : List α,t.length≤4 → 6≤(univ.image (fun q => M.evalFrom q t)).card) →
    (∀ v : List α,v.length≤2 →
      Set.BijOn (fun q => M.evalFrom q (v++[a]))
        (↑(univ.image (fun q => M.step q a)) : Set σ)
        (↑(univ.image (fun q => M.step q a)) : Set σ)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    Fintype.card σ = 14 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (a : α) → (univ.image (fun q => M.step q a)).card = 6 →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ t : List α,t.length≤5 → 6≤(univ.image (fun q => M.evalFrom q t)).card) →
    (∀ v : List α,v.length≤3 →
      Set.BijOn (fun q => M.evalFrom q (v++[a]))
        (↑(univ.image (fun q => M.step q a)) : Set σ)
        (↑(univ.image (fun q => M.step q a)) : Set σ)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H3 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → (∀ x y,∃ w : List α,M.evalFrom x w=y) →
    (a : α) → (univ.image (fun q => M.step q a)).card=6 →
    15≤Fintype.card Q → Fintype.card Q≤21 →
    (∀ v : List α,v.length≤(if Fintype.card Q≤16 then 6 else
        if Fintype.card Q=17 then 8 else if Fintype.card Q≤19 then 9 else 10) →
      6≤(univ.image (fun q => M.evalFrom q v)).card) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2

def H4 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → 6≤Fintype.card Q →
    (b : List α) → (univ.image (fun q => M.evalFrom q b)).card≤6 →
    (t : List α) → (univ.image (fun q => M.evalFrom q t)).card≤5 →
    (L : ℕ) →
    (9*t.length+3*b.length+11*Fintype.card Q≤L+34 ∨
      ((∀ x y,∃ w : List α,M.evalFrom x w=y) ∧
       ∃ k : ℕ,Fintype.card Q<5+3*k ∧
         9*t.length+3*b.length+10*Fintype.card Q+k≤L+30 ∧
         17*t.length+12*k+4*Fintype.card Q≤L+16)) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L

/-- None of the parent's extra exclusions are needed in this interval. -/
theorem fromFifteen (long : H3) (cheap : H4)
    {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (lo : 15≤Fintype.card Q) (hi : Fintype.card Q≤21) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases all : ∀ v : List α,v.length≤(if Fintype.card Q≤16 then 6 else
        if Fintype.card Q=17 then 8 else if Fintype.card Q≤19 then 9 else 10) →
      6≤(univ.image (fun q => M.evalFrom q v)).card
  · exact long M hs reach a rank lo hi all
  push Not at all
  obtain ⟨t,tl,tr⟩ := all
  have enough (N k : ℕ) (n : Fintype.card Q=N) (room : N<5+3*k)
      (b : 12*t.length+10*N+k≤(N-1)^2+30) (d : 17*t.length+12*k+4*N≤(N-1)^2+16) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
    cheap M hs (by omega) t (by omega) t (by omega) _
      (Or.inr ⟨reach,k,by omega,by rw [n];omega,by rw [n];exact d⟩)
  have bounds : Fintype.card Q=15 ∨ Fintype.card Q=16 ∨ Fintype.card Q=17 ∨ Fintype.card Q=18 ∨
      Fintype.card Q=19 ∨ Fintype.card Q=20 ∨ Fintype.card Q=21 := by omega
  rcases bounds with n|n|n|n|n|n|n <;> norm_num [n] at tl
  · apply enough 15 4 n (by decide) <;> norm_num <;> omega
  · apply enough 16 4 n (by decide) <;> norm_num <;> omega
  · apply enough 17 5 n (by decide) <;> norm_num <;> omega
  · apply enough 18 5 n (by decide) <;> norm_num <;> omega
  · apply enough 19 5 n (by decide) <;> norm_num <;> omega
  · apply enough 20 6 n (by decide) <;> norm_num <;> omega
  · apply enough 21 6 n (by decide) <;> norm_num <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro low mid long cheap α Q inst dec M hn hs reach hard norank3 excluded top has none
  classical
  obtain ⟨a,rank⟩ := has
  by_cases big : 15≤Fintype.card Q
  · exact fromFifteen long cheap M hs reach a rank big top
  by_cases n : Fintype.card Q=13
  · by_cases safe : ∀ t : List α,t.length≤4 → 6≤(univ.image (fun q => M.evalFrom q t)).card
    · exact low M n hs reach hard norank3 excluded a rank none safe (returns M a rank 2 safe)
    push Not at safe
    obtain ⟨t,tl,bad⟩ := safe
    exact cheap M hs (by omega) [a] rank.le t (by omega) _
      (Or.inr ⟨reach,3,by omega,by norm_num [n];omega,by norm_num [n];omega⟩)
  · have eq : Fintype.card Q=14 := by omega
    by_cases safe : ∀ t : List α,t.length≤5 → 6≤(univ.image (fun q => M.evalFrom q t)).card
    · exact mid M eq hs reach hard norank3 excluded a rank none safe (returns M a rank 3 safe)
    push Not at safe
    obtain ⟨t,tl,bad⟩ := safe
    exact cheap M hs (by omega) [a] rank.le t (by omega) _
      (Or.inl (by norm_num [eq];omega))

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-
# Returning to a six-state image

This file uses the rank-six sections of cerny-proof-notes by @wzcxykcywl233.
The ball, short exit, rank-two prefix and pair pool arguments below are
adapted from the rank-five reduction R1.H1.R1.H2.R3, including the shortest
exit argument of @neiam00. The fiber collision and Pin lemmas come from
the imported parent. All costs count symbols of the original alphabet.
-/
namespace LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
theorem rank_two_prefix {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4) :
    ∃ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 2 ∧
      v.length ≤ 4 * u.length + 3 * Fintype.card Q - 8 := by
  have step : ∃ z : List α, (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 3 ∧
      z.length ≤ 2 * u.length + Fintype.card Q - 3 := by
    by_cases h : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 3
    · exact ⟨u, h, by omega⟩
    obtain ⟨z, hz, hl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨z, by omega, by omega⟩
  obtain ⟨z, hz, hl⟩ := step
  by_cases h : (Finset.univ.image (fun q => M.evalFrom q z)).card ≤ 2
  · exact ⟨z, h, by omega⟩
  obtain ⟨v, hv, hlv⟩ := pin_image_compression M hs z (by omega)
  exact ⟨v, by omega, by omega⟩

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

/-- The last pair is reached after a rank-four entrance. Credit for the
finite shortest-exit argument used below belongs to @neiam00, PR #174417. -/
theorem pair_pool_reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (u : List α)
    (hu : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (P : Finset (Finset Q)) (d : ℕ) (hP : P ⊆ Finset.univ.powersetCard 2)
    (fast : ∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d := by
  classical
  obtain ⟨v,hv,hl⟩ := rank_two_prefix M hs hn u hu
  let S := Finset.univ.image (fun q => M.evalFrom q v)
  let A : DFA α (Finset Q) := { step := fun X a => X.image (fun q => M.step q a), start := S, accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image (fun q => M.evalFrom q w) := by
    induction w generalizing X with
    | nil => simp
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  let D := Finset.univ.powersetCard 2 \ P
  obtain ⟨r,z,hr⟩ := hs
  have blanket : (A.evalFrom S r).card ≤ 1 := by
    rw [eval]
    apply Finset.card_le_one.mpr
    rintro _ hx _ hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hr x).trans (hr y).symm
  have out : A.evalFrom S r ∉ D := by
    intro h
    have c := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    omega
  obtain ⟨t,ht,tl⟩ := short_exit A S D ⟨r,out⟩
  let X := A.evalFrom S t
  have xle : X.card ≤ 2 := by
    change (A.evalFrom S t).card ≤ 2
    rw [eval]; exact Finset.card_image_le.trans hv
  have last : ∃ l : List α, l.length ≤ d ∧ (A.evalFrom X l).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact ⟨[], by simp, h⟩
    have exactTwo : X.card = 2 := by omega
    have hp : X ∈ P := by
      by_contra h'
      apply ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, exactTwo⟩, h'⟩
    obtain ⟨l,hl,hx⟩ := fast _ hp
    exact ⟨l,hl,by rw [eval]; exact hx⟩
  obtain ⟨l,ll,lx⟩ := last
  have finalImg : Finset.univ.image (fun q => M.evalFrom q (v ++ t ++ l)) = A.evalFrom X l := by
    simp [X, S, eval, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨v ++ t ++ l, sync_of_one M (finalImg ▸ lx), ?_⟩
  change t.length ≤ (Finset.univ.powersetCard 2 \ P).card at tl
  rw [Finset.card_sdiff_of_subset hP, Finset.card_powersetCard, Finset.card_univ] at tl
  simp only [List.length_append]; omega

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

/- Every independent triple in a regular graph on six vertices has an
independent complement. At degree at least two these are the only two
independent triples. At degree one the three matching blocks give a coloring. -/
namespace RegularSixEdges
open Finset SixReturnMotion EdgeOrbitSix

def Adj (E : Family) (x y : I) := x≠y ∧ ({x,y}:Edge)∈E
noncomputable def nb (E : Family) (x : I) : Edge := by
  classical
  exact univ.filter (Adj E x)
def Indep (E : Family) (T : Edge) := ∀ x∈T,∀ y∈T,¬Adj E x y

theorem mem_nb (E : Family) (x y : I) : y∈nb E x ↔ Adj E x y := by
  classical
  simp [nb]
theorem symm {E : Family} {x y : I} : Adj E x y ↔ Adj E y x := by simp [Adj,ne_comm,Finset.pair_comm]
theorem action_adj (A : Set Perm) (K : Edge) (b : A) (x y : I) :
    Adj (orbitEdges A K) (b.val x) (b.val y) ↔ Adj (orbitEdges A K) x y := by
  have inv := back_iff K b ({b.val x,b.val y}:Edge)
  have eq : back b ({b.val x,b.val y}:Edge)={x,y} := by simp [push,back]
  simp only [Adj,b.val.injective.ne_iff,←inv,eq]

theorem regular (A : Set Perm) (K : Edge) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j) :
    ∃ d,∀ x,(nb (orbitEdges A K) x).card=d := by
  let E := orbitEdges A K
  have step (i : I) (b : A) : (nb E (b.val i)).card=(nb E i).card := by
    have e : nb E (b.val i)=(nb E i).image b.val := by
      ext j
      rw [mem_nb]
      constructor
      · intro h
        refine mem_image.mpr ⟨b.val.symm j,(mem_nb _ _ _).mpr ?_,b.val.apply_symm_apply _⟩
        exact (action_adj A K b i (b.val.symm j)).mp (by simpa using h)
      · rintro h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact (action_adj A K b i q).mpr ((mem_nb _ _ _).mp hq)
    rw [e,card_image_of_injective _ b.val.injective]
  have seq (w : List A) (i : I) : (nb E ((action A).evalFrom i w)).card=(nb E i).card := by
    induction w generalizing i with
    | nil => rfl
    | cons b w ih => exact (ih (b.val i)).trans (step i b)
  refine ⟨(nb E 0).card,?_⟩
  intro i
  obtain ⟨w,eq⟩ := reach 0 i
  exact eq ▸ seq w 0

theorem indep_iff (E : Family) (valid : ∀ U∈E,U.card=2) (T : Edge) :
    Indep E T ↔ ¬∃ U∈E,U⊆T := by
  constructor
  · rintro h ⟨U,hu,ut⟩
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (valid U hu)
    exact h x (ut (by simp)) y (ut (by simp)) ⟨ne,hu⟩
  · intro h x hx y hy adj
    exact h ⟨{x,y},adj.2,by simp [insert_subset_iff,hx,hy]⟩

theorem opposing (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (T : Edge)
    (tr : T.card=3) (free : Indep E T) :
    ∀ x y,Adj E x y → (x∈T ↔ y∉T) := by
  classical
  have tc : Tᶜ.card=3 := by rw [card_compl,tr,Fintype.card_fin]
  have cover (x : I) (hx : x∈T) : Tᶜ.filter (Adj E x)=nb E x := by
    ext y;simp only [mem_filter,mem_compl,mem_nb,and_iff_right_iff_imp]
    exact fun adj hy => free x hx y hy adj
  have inC (x : I) : T.filter (Adj E x)⊆nb E x := by
    intro t ht;exact (mem_nb _ _ _).mpr (mem_filter.mp ht).2
  have cross : (∑ x∈T,(Tᶜ.filter (Adj E x)).card)=∑ y∈Tᶜ,(T.filter (Adj E y)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro y _
    apply sum_congr rfl;intro x _
    rw [symm (E:=E) (x:=x) (y:=y)]
  have l : (∑ x∈T,(Tᶜ.filter (Adj E x)).card)=3*d := by
    calc
      _=∑ _x∈T,d := sum_congr rfl (fun x hx => by rw [cover x hx,reg])
      _=_ := by simp [tr]
  have r : ∀ x∈Tᶜ, T.filter (Adj E x)=nb E x := by
    intro x hx
    apply eq_of_subset_of_card_le (inC x)
    by_contra! small
    have less := sum_lt_sum (s:=Tᶜ) (f:=fun y => (T.filter (Adj E y)).card) (g:=fun _ => d)
      (fun y _ => (card_le_card (inC y)).trans (reg y).le) ⟨x,hx,small.trans_eq (reg x)⟩
    rw [←cross,l] at less;simp [tc] at less
  intro x y h
  constructor
  · exact fun hx hy => free x hx y hy h
  · intro no
    by_contra outside
    have h' := (mem_nb E x y).mpr h
    rw [←r x (mem_compl.mpr outside)] at h'
    exact no (mem_filter.mp h').1

theorem only_sides (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (many : 2≤d)
    (T V : Edge) (tc : T.card=3) (vc : V.card=3) (ft : Indep E T) (fv : Indep E V) : V=T ∨ V=Tᶜ := by
  classical
  have oppT := opposing E d reg T tc ft
  have oppV := opposing E d reg V vc fv
  have tcomp : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  have same (x : I) (hx : x∈T) (y : I) (hy : y∈T) : x∈V ↔ y∈V := by
    have sub (z : I) (hz : z∈T) : nb E z⊆Tᶜ := fun t ht => mem_compl.mpr ((oppT _ _ ((mem_nb _ _ _).mp ht)).mp hz)
    have inter : ((nb E x)∩(nb E y)).Nonempty := by
      by_contra! empty
      have up := card_le_card (union_subset (sub x hx) (sub y hy))
      have both := card_union_add_card_inter (nb E x) (nb E y)
      rw [empty,card_empty,reg,reg] at both;omega
    obtain ⟨t,ht⟩ := inter
    exact (oppV _ _ ((mem_nb _ _ _).mp (mem_inter.mp ht).1)).trans
      (oppV _ _ ((mem_nb _ _ _).mp (mem_inter.mp ht).2)).symm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  by_cases h : x∈V
  · exact Or.inl (eq_of_subset_of_card_le (fun y hy => (same x hx y hy).mp h) (by omega)).symm
  · apply Or.inr
    apply eq_of_subset_of_card_le _ (by omega)
    intro y hy;apply mem_compl.mpr
    exact fun yt => h ((same x hx y yt).mpr hy)

end RegularSixEdges

/- Count only the orbit edges outside the destination; this also applies
when the full orbit lies inside a small bipartite graph. -/
namespace SmallEdgeRoute
open Finset SixReturnMotion EdgeOrbitSix

theorem by_count (A : Set Perm) (K T : Edge) (S : Family)
    (outside : ∀ U∈orbitEdges A K,¬U⊆T → U∈S)
    (hit : ∃ U∈orbitEdges A K,U⊆T) :
    ∃ w : List A,w.length≤S.card ∧ pre A K w⊆T := by
  classical
  have search (m : ℕ) : ∀ (X : Family) (j : ℕ),S.card+1-X.card≤ m → K∈X → X⊆orbitEdges A K →
      (∀ U∈X, ∃ w : List A,w.length≤j ∧ pre A K w=U) →
      j+(S.card+1-X.card)≤S.card → ∃ w : List A,w.length≤S.card ∧ pre A K w⊆T := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X j fuel start inside paid budget
      by_cases hh : ∃ U∈X,U⊆T
      · obtain ⟨U,hU,ut⟩ := hh
        obtain ⟨w,wl,eq⟩ := paid U hU
        exact ⟨w,by omega,eq ▸ ut⟩
      have sub : X⊆S := fun U hU => outside _ (inside hU) (fun ut => hh ⟨U,hU,ut⟩)
      have cardX := card_le_card sub
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨V,hV,vt⟩ := hit
        obtain ⟨U,hU,b,out⟩ := can_leave A K X start ⟨V,hV,fun h => hh ⟨V,h,vt⟩⟩
        let Y := insert (back b U) X
        have yc : Y.card=X.card+1 := card_insert_of_notMem out
        apply ih m (by omega) Y (j+1) (by omega) (mem_insert_of_mem start)
          (insert_subset (back_mem _ _ _ _ (inside hU)) inside) _ (by omega)
        intro W hW
        rcases mem_insert.mp hW with rfl|old
        · obtain ⟨w,wl,eq⟩ := paid U hU
          exact ⟨b::w,by simp;omega,by rw [pre_cons,eq]⟩
        · obtain ⟨w,wl,eq⟩ := paid W old
          exact ⟨w,by omega,eq⟩
  apply search S.card {K} 0 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) _ (by simp)
  intro U hU
  exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hU).symm⟩

def cross (T : Edge) : Family := T.biUnion (fun x => Tᶜ.image (fun y => {x,y}))

theorem cross_bound (T : Edge) (tc : T.card=3) : (cross T).card≤9 := by
  have sum := card_biUnion_le (s:=T) (t:=fun x => Tᶜ.image (fun y => ({x,y}:Edge)))
  have up := sum_le_sum (s:=T) (fun x _ => (card_image_le : (Tᶜ.image (fun y => ({x,y}:Edge))).card≤Tᶜ.card))
  have c : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  change (cross T).card≤_ at sum
  simp [tc,c] at up
  omega

theorem in_cross (T : Edge) {x y : I} (hx : x∈T) (hy : y∉T) : ({x,y}:Edge)∈cross T :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_compl.mpr hy,rfl⟩⟩

theorem cross_seven (T V : Edge) (tc : T.card=3) (vc : V.card=3) (v1 : V≠T) (v2 : V≠Tᶜ) :
    (cross T \ V.powersetCard 2).card≤7 := by
  classical
  have comp : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  have intersection (S : Edge) (sc : S.card=3) (ns : V≠Sᶜ) : (V∩S).Nonempty := by
    by_contra! empty
    have co : V⊆Sᶜ := by
      intro x hx;apply mem_compl.mpr
      intro hs;have hh : x∈V∩S := mem_inter.mpr ⟨hx,hs⟩
      simp [empty] at hh
    exact ns (eq_of_subset_of_card_le co (by rw [card_compl,vc,sc,Fintype.card_fin]))
  obtain ⟨x,hx⟩ := intersection T tc v2
  obtain ⟨y,hy⟩ := intersection Tᶜ comp (by simpa using v1)
  obtain ⟨vx,xt⟩ := mem_inter.mp hx
  obtain ⟨vy,yc⟩ := mem_inter.mp hy
  have yt := mem_compl.mp yc
  have xy : x≠y := fun eq => yt (eq ▸ xt)
  obtain ⟨z,vz,zx,zy⟩ : ∃ z∈V,z≠x ∧ z≠y := by
    by_contra! h
    have sub : V⊆{x,y} := by
      intro t ht;simp only [mem_insert,mem_singleton]
      by_cases e : t=x
      · exact Or.inl e
      · exact Or.inr (h t ht e)
    have up := card_le_card sub
    rw [card_pair xy] at up;omega
  let Y := V.powersetCard 2 ∩ cross T
  have av : ({x,y}:Edge)∈Y := mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vx,vy],card_pair xy⟩,in_cross T xt yt⟩
  have force (U : Edge) (hu : U∈Y) (zU : z∈U) : 2≤Y.card := by
    have ne : U≠{x,y} := by intro e;simpa [e,zx,zy] using zU
    have h := card_le_card (show ({U,{x,y}}:Family)⊆Y by simp [insert_subset_iff,hu,av])
    rwa [card_pair ne] at h
  have lower : 2≤Y.card := by
    by_cases iz : z∈T
    · apply force {z,y} _ (by simp)
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vz,vy],card_pair zy⟩,in_cross T iz yt⟩
    · apply force {x,z} _ (by simp)
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,vx,vz],card_pair zx.symm⟩,in_cross T xt iz⟩
  have up := cross_bound T tc
  rw [card_sdiff]
  change 2≤(V.powersetCard 2 ∩ cross T).card at lower
  omega

end SmallEdgeRoute

/- Transport of an explicitly counted kernel edge to a collision among
at most three representatives. -/
namespace TripleMergeTools
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix

def Lands {α Q : Type*} (M : DFA α Q) (e : I → Q) (R : Edge) (z : List α) (V : Edge) :=
  ∀ i∈R,∃ j∈V,M.evalFrom (e i) z=e j

theorem glue {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q)
    (R V : Edge) (z u : List α) (lands : Lands M e R z V)
    (two : (V.image (fun i => M.evalFrom (e i) u)).card≤2) :
    (R.image (fun i => M.evalFrom (e i) (z++u))).card≤2 := by
  apply (card_le_card (t:=V.image (fun i => M.evalFrom (e i) u)) _).trans two
  intro q h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,eq⟩ := lands i hi
  exact mem_image.mpr ⟨j,hj,by rw [DFA.evalFrom_of_append,eq]⟩

theorem loses {Q : Type*} [DecidableEq Q] (f : I → Q) (R : Edge) (rc : R.card≤3)
    (x y : I) (hx : x∈R) (hy : y∈R) (ne : x≠y) (eq : f x=f y) : (R.image f).card≤2 := by
  have le := (card_image_le (s:=R) (f:=f))
  by_contra! big
  have same : (R.image f).card=R.card := by omega
  exact ne ((injOn_of_card_image_eq same) hx hy eq)

theorem on_edge {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q) (A : Set Perm)
    (x y : I) (ne : x≠y) (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (merge : s x=s y) (R : Edge) (rc : R.card≤3) (w : List A) (raw : List α)
    (act : ∀ i,M.evalFrom (e i) raw=e ((action A).evalFrom i w)) (target : pre A {x,y} w⊆R) :
    (R.image (fun i => M.evalFrom (e i) (raw++h))).card≤2 := by
  obtain ⟨g,hg⟩ := eval_perm A w
  have into (i : I) (good : i∈({x,y}:Edge)) : g.symm i∈R := by
    apply target
    apply (mem_pre _ _ _ _).mpr
    rwa [hg,g.apply_symm_apply]
  apply loses _ R rc (g.symm x) (g.symm y) (into x (by simp)) (into y (by simp)) (fun eq => ne (g.symm.injective eq))
  simp [DFA.evalFrom_of_append,act,hg,gate,merge]

theorem cost_le {A : Type*} (p : A → ℕ) (bound : ∀ b,p b≤9) (w : List A) : cost p w≤9*w.length := by
  induction w with
  | nil => simp
  | cons b w ih => simp [Nat.mul_succ];have := bound b;omega

end TripleMergeTools

/- Use the colors of the cheap kernel-edge graph in the original table.
Two representatives of the same color already have their positive route.
Otherwise all three colors occur in the actual triple and Pin is applicable. -/
namespace ColorPhysical
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem shorten {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (A : Set Perm) (p : A → ℕ) (B : ℕ)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y)
    (color : I → Fin 3) (ontoColor : Function.Surjective color)
    (tight : ∀ i j,color i=color j → i=j ∨ ColorBall.CheapPair A p B {x,y} i j)
    (T : Edge) (small : T.card≤3) :
    ∃ u : List α,u.length≤(Fintype.card Q-1)+B+h.length ∧ (T.image (fun i => M.evalFrom (e i) u)).card≤2 := by
  classical
  have finish (V : Edge) (sz : V.card≤3) (i j : I) (ii : i∈V) (jj : j∈V)
      (g : ColorBall.CheapPair A p B {x,y} i j) :
      ∃ u : List α,u.length≤B+h.length ∧ (V.image (fun q => M.evalFrom (e q) u)).card≤2 := by
    obtain ⟨_,w,wl,eq⟩ := g
    obtain ⟨u,ul,ac⟩ := raw w
    have into : pre A {x,y} w⊆V := by rw [eq];simp [insert_subset_iff,ii,jj]
    exact ⟨u++h,by simp;omega,on_edge M e A x y xy h s gate hit V sz w u ac into⟩
  by_cases low : T.card≤2
  · exact ⟨[],by simp,card_image_le.trans low⟩
  have tr : T.card=3 := by omega
  let label (z : T) := color z.val
  by_cases inj : Function.Injective label
  swap
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,eq,ne⟩ := inj
    have diff : i.val≠j.val := fun h => ne (Subtype.ext h)
    obtain ⟨u,ul,last⟩ := finish T small i.val j.val i.property j.property ((tight _ _ eq).resolve_left diff)
    exact ⟨u,by omega,last⟩
  let cc := color ∘ c
  have os : Function.Surjective cc := ontoColor.comp onto
  have sz : Fintype.card T=Fintype.card (Fin 3) := by rw [Fintype.card_coe,Fintype.card_fin,tr]
  let labels : T ≃ Fin 3 := Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,sz⟩)
  let rep (z : Fin 3) : Q := e (labels.symm z).val
  have three : Fintype.card (Fin 3)=3 := Fintype.card_fin _
  have enough : 3≤Fintype.card Q := three ▸ Fintype.card_le_of_surjective cc os
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs cc os rep (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩ := bad
  let row (k : I) := c (M.evalFrom (e k) v)
  let W := T.image row
  let i' := labels.symm i
  let j' := labels.symm j
  have ne : i'.val≠j'.val := fun eq => diff (labels.symm.injective (Subtype.ext eq))
  have act (k : I) : M.evalFrom (e k) (v++[a])=e (row k) := by simpa [row,DFA.evalFrom_of_append] using entry (M.evalFrom (e k) v)
  have land : Lands M e T (v++[a]) W := fun k hk => ⟨row k,mem_image_of_mem _ hk,act k⟩
  have tw : W.card≤3 := card_image_le.trans small
  rcases tight (row i'.val) (row j'.val) same with eq|edge
  · have two := loses row T small i'.val j'.val i'.property j'.property ne eq
    have t := glue M e T W (v++[a]) [] land (card_image_le.trans two)
    exact ⟨v++[a],by simp;omega,by simpa using t⟩
  · obtain ⟨u,ul,two⟩ := finish W tw _ _ (mem_image_of_mem _ i'.property) (mem_image_of_mem _ j'.property) edge
    exact ⟨(v++[a])++u,by simp;omega,glue M e T W _ _ land two⟩

end ColorPhysical

/- Reaching a kernel edge from a three-point configuration uses at most six
expensive expansions among at most twelve expansions of the inverse edge ball. -/
namespace WeightedEdgeRoute
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix

def FixedEdge {A : Set Perm} (cheap : A → Prop) (U : Edge) := ∀ b,cheap b → back b U=U
noncomputable def weight {A : Set Perm} (cheap : A → Prop) (X : Family) : ℕ := by
  classical
  exact X.card+(X.filter (FixedEdge cheap)).card

theorem stable_weight {A : Set Perm} (cheap : A → Prop) (X : Family)
    (nz : X.Nonempty) (inv : StableEdges cheap X) : 2≤weight cheap X := by
  classical
  have pos := card_pos.mpr nz
  by_cases two : 2≤X.card
  · unfold weight;omega
  obtain ⟨U,eq⟩ := card_eq_one.mp (show X.card=1 by omega)
  have fix : FixedEdge cheap U := by
    intro b bc
    simpa [eq] using inv U (eq ▸ mem_singleton_self _) b bc
  have h : ({U} : Family).filter (FixedEdge cheap)={U} := by ext V;simp; rintro rfl;exact fix
  rw [weight,eq,h];simp

theorem step_weight {A : Set Perm} (cheap : A → Prop) (X Y : Family) (inc : X⊂Y)
    (sx : StableEdges cheap X) (sy : StableEdges cheap Y) : weight cheap X+2≤weight cheap Y := by
  classical
  let Z := Y\X
  have ne : Z.Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inc.le).mp inc))
  have st : StableEdges cheap Z := by
    intro U h b bc
    exact mem_sdiff.mpr ⟨sy U (mem_sdiff.mp h).1 b bc,fun t => (mem_sdiff.mp h).2 ((reflect cheap X sx b bc U).mp t)⟩
  have dz := stable_weight cheap Z ne st
  have incf := filter_subset_filter (FixedEdge cheap) inc.le
  have cardZ : Z.card=Y.card-X.card := card_sdiff_of_subset inc.le
  have eq : (Z.filter (FixedEdge cheap))=(Y.filter (FixedEdge cheap))\(X.filter (FixedEdge cheap)) := by
    ext U;simp [Z];tauto
  unfold weight at dz ⊢
  rw [eq,card_sdiff_of_subset incf,cardZ] at dz
  have a := card_le_card inc.le
  have b := card_le_card incf
  omega

theorem bound (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (cp : ∀ a,cheap a → p a≤7) (fp : ∀ a,p a≤9)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K R : Edge) (kc : K.card=2) (triple : R.card=3)
    (hit : ∃ U∈orbitEdges A K,U⊆R) :
    ∃ w : List A,cost p w≤96 ∧ pre A K w⊆R := by
  classical
  let E := orbitEdges A K
  let S := (univ : Edge).powersetCard 2 \ R.powersetCard 2
  have sub2 : R.powersetCard 2 ⊆ (univ : Edge).powersetCard 2 := by
    intro U h;exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have nS : S.card=12 := by
    dsimp [S];rw [card_sdiff_of_subset sub2,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin,triple];decide
  have wsz (X : Family) (xs : X⊆S) : weight cheap X≤13 := by
    have one : (X.filter (FixedEdge cheap)).card≤1 := by
      apply card_le_one.mpr
      intro U hu V hv
      have edgeCard (Z) (hZ : Z∈X) : Z.card=2 := (mem_powersetCard.mp (mem_sdiff.mp (xs hZ)).1).2
      exact fixed_unique cheap chain U V (edgeCard _ (mem_filter.mp hu).1) (edgeCard _ (mem_filter.mp hv).1)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hh := card_le_card xs
    unfold weight;omega
  have solve (m : ℕ) : ∀ (X : Family) (s j : ℕ),13-X.card≤ m → K∈X → X⊆E → j≤7 →
      (∀ U∈X,∃ w : List A,cost p w≤ s ∧ pre A K w=U) →
      (∀ Y : Family,X⊆Y → Y⊆S → StableEdges cheap Y → 2*j≤weight cheap Y) →
      s+7*(13-X.card)+2*(7-j)≤96 → ∃ w : List A,cost p w≤96 ∧ pre A K w⊆R := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X s j fuel start inside jcap paid history budget
      by_cases good : ∃ U∈X,U⊆R
      · obtain ⟨U,hU,hr⟩ := good
        obtain ⟨w,hl,eq⟩ := paid _ hU
        exact ⟨w,by omega,eq ▸ hr⟩
      have xs : X⊆S := by
        intro U hu
        have size := (EdgeOrbitSix.size _ _ U (inside hu)).trans kc
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,
          fun h => good ⟨U,hu,(mem_powersetCard.mp h).1⟩⟩
      have maxX : X.card≤12 := (card_le_card xs).trans nS.le
      cases m with
      | zero => omega
      | succ m =>
        have miss : ∃ U∈orbitEdges A K,U∉X := by
          obtain ⟨U,he,hr⟩ := hit; exact ⟨U,he,fun hu => good ⟨U,hu,hr⟩⟩
        by_cases st : StableEdges cheap X
        · obtain ⟨U,hU,b,out⟩ := can_leave A K X start miss
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          have jc : j≤6 := by have h := history X Subset.rfl xs st;have z := wsz X xs;omega
          apply ih m (by omega) Y (s+9) (j+1) (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) (by omega)
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := fp b;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz zs sz
            have xz : X⊂Z := lt_of_lt_of_le (ssubset_insert out) yz
            have a := history X Subset.rfl xs st
            have z := step_weight cheap X Z xz st sz
            omega
          · omega
        · unfold StableEdges at st
          push Not at st
          obtain ⟨U,hU,b,bc,out⟩ := st
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          apply ih m (by omega) Y (s+7) j (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) jcap
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := cp b bc;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz
            exact history Z ((subset_insert _ _).trans yz)
          · omega
  apply solve 12 {K} 0 1 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) (by decide)
  · intro U hu
    exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hu).symm⟩
  · intro Y inc _ sy
    exact stable_weight cheap Y (singleton_nonempty K |>.mono inc) sy
  · simp

end WeightedEdgeRoute

/- A reusable price for inverse motion inside an arbitrary pool of B safe edges. -/
namespace ParamEdgeRoute
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix WeightedEdgeRoute

theorem to_predicate (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (C D B : ℕ) (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K : Edge) (goal : Edge → Prop) (S : Family) (legal : ∀ U∈S,U.card=2) (nS : S.card≤B)
    (outside : ∀ U∈orbitEdges A K,¬goal U → U∈S) (hit : ∃ U∈orbitEdges A K,goal U) :
    ∃ w : List A,cost p w≤B*C+((B+1)/2)*D ∧ goal (pre A K w) := by
  classical
  let E := orbitEdges A K
  let J := (B+1)/2
  have wsz (X : Family) (xs : X⊆S) : weight cheap X≤B+1 := by
    have one : (X.filter (FixedEdge cheap)).card≤1 := by
      apply card_le_one.mpr
      intro U hu V hv
      have edgeCard (Z) (hZ : Z∈X) : Z.card=2 := legal Z (xs hZ)
      exact fixed_unique cheap chain U V (edgeCard _ (mem_filter.mp hu).1) (edgeCard _ (mem_filter.mp hv).1)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2
    have hh := card_le_card xs
    unfold weight;omega
  have solve (m : ℕ) : ∀ (X : Family) (s j : ℕ),B+1-X.card≤ m → K∈X → X⊆E → j≤J+1 →
      (∀ U∈X,∃ w : List A,cost p w≤ s ∧ pre A K w=U) →
      (∀ Y : Family,X⊆Y → Y⊆S → StableEdges cheap Y → 2*j≤weight cheap Y) →
      s+(B+1-X.card)*C+(J+1-j)*D≤B*C+J*D → ∃ w : List A,cost p w≤B*C+J*D ∧ goal (pre A K w) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X s j fuel start inside jcap paid history budget
      by_cases good : ∃ U∈X,goal U
      · obtain ⟨U,hU,hr⟩ := good
        obtain ⟨w,hl,eq⟩ := paid _ hU
        exact ⟨w,by omega,eq ▸ hr⟩
      have xs : X⊆S := fun U hu => outside U (inside hu) (fun ut => good ⟨U,hu,ut⟩)
      have maxX : X.card≤B := (card_le_card xs).trans nS
      cases m with
      | zero => omega
      | succ m =>
        have miss : ∃ U∈orbitEdges A K,U∉X := by
          obtain ⟨U,he,hr⟩ := hit; exact ⟨U,he,fun hu => good ⟨U,hu,hr⟩⟩
        by_cases st : StableEdges cheap X
        · obtain ⟨U,hU,b,out⟩ := can_leave A K X start miss
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          have jc : j≤J := by have h := history X Subset.rfl xs st;have z := wsz X xs;dsimp only [J];omega
          apply ih m (by omega) Y (s+C+D) (j+1) (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) (by omega)
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := fp b;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz zs sz
            have xz : X⊂Z := lt_of_lt_of_le (ssubset_insert out) yz
            have a := history X Subset.rfl xs st
            have z := step_weight cheap X Z xz st sz
            omega
          · have r₁ : B+1-X.card=(B+1-Y.card)+1 := by omega
            have r₂ : J+1-j=(J+1-(j+1))+1 := by omega
            rw [r₁,r₂,Nat.add_mul,Nat.add_mul,one_mul,one_mul] at budget
            omega
        · unfold StableEdges at st
          push Not at st
          obtain ⟨U,hU,b,bc,out⟩ := st
          let Y := insert (back b U) X
          have yc : Y.card=X.card+1 := card_insert_of_notMem out
          apply ih m (by omega) Y (s+C) j (by omega) (mem_insert_of_mem start)
            (insert_subset (back_mem A K U b (inside hU)) inside) jcap
          · intro V hV
            rcases mem_insert.mp hV with rfl|hold
            · obtain ⟨w,hl,eq⟩ := paid U hU
              exact ⟨b::w,by simp;have := cp b bc;omega,by rw [pre_cons,eq]⟩
            · obtain ⟨w,hl,eq⟩ := paid V hold
              exact ⟨w,by omega,eq⟩
          · intro Z yz
            exact history Z ((subset_insert _ _).trans yz)
          · have r₁ : B+1-X.card=(B+1-Y.card)+1 := by omega
            rw [r₁,Nat.add_mul,one_mul] at budget
            omega
  apply solve B {K} 0 1 (by simp) (by simp) (singleton_subset_iff.mpr (seed _ _)) (by omega)
  · intro U hu
    exact ⟨[],by simp,(pre_nil _ _).trans (mem_singleton.mp hu).symm⟩
  · intro Y inc _ sy
    exact stable_weight cheap Y (singleton_nonempty K |>.mono inc) sy
  · simp [J]


theorem bound (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (C D B : ℕ) (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (K R : Edge) (S : Family) (legal : ∀ U∈S,U.card=2) (nS : S.card≤B)
    (outside : ∀ U∈orbitEdges A K,¬U⊆R → U∈S) (hit : ∃ U∈orbitEdges A K,U⊆R) :
    ∃ w : List A,cost p w≤B*C+((B+1)/2)*D ∧ pre A K w⊆R :=
  to_predicate A p cheap C D B cp fp chain K (fun U => U⊆R) S legal nS outside hit

end ParamEdgeRoute

/- Partition the fifteen physical-label pairs by their positive permutation
orbits; moving inside one class pays for its own distinct edges. -/
namespace OrbitPairClasses
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth RegularSixEdges

theorem contained (A : Set Perm) (K U : Edge) (hit : U∈orbitEdges A K) :
    orbitEdges A U⊆orbitEdges A K := by
  intro V hv
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hv
  clear hv
  induction w with
  | nil => simpa using hit
  | cons a w ih => rw [pre_cons];exact back_mem _ _ _ _ ih

theorem same (A : Set Perm) (K U : Edge) (hit : U∈orbitEdges A K) :
    orbitEdges A U=orbitEdges A K := by
  apply le_antisymm (contained A K U hit)
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hit
  clear hit
  apply contained
  induction w with
  | nil => simp [seed]
  | cons a w ih =>
    rw [pre_cons]
    have member := (back_iff (back a (pre A K w)) a (pre A K w)).mp (seed A _)
    exact contained _ _ _ member ih

noncomputable def classes (A : Set Perm) : Finset Family :=
  (univ.powersetCard 2 : Family).image (orbitEdges A)

theorem of_pair (A : Set Perm) (U : Edge) (sz : U.card=2) :
    orbitEdges A U∈classes A := mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)

theorem member (A : Set Perm) (E : Family) (h : E∈classes A) :
    ∀ U∈E,U.card=2 ∧ orbitEdges A U=E := by
  obtain ⟨K,hk,rfl⟩ := mem_image.mp h
  have k := (mem_powersetCard.mp hk).2
  exact fun U hu => ⟨(EdgeOrbitSix.size _ _ _ hu).trans k,same _ _ _ hu⟩

theorem nonempty (A : Set Perm) (E : Family) (h : E∈classes A) : E.Nonempty := by
  obtain ⟨K,_,rfl⟩ := mem_image.mp h
  exact ⟨K,seed _ _⟩

theorem disjoint (A : Set Perm) :
    ((classes A : Finset Family) : Set Family).PairwiseDisjoint id := by
  intro E he F hf ne
  apply disjoint_left.mpr
  intro U hu hv
  exact ne ((member A E he U hu).2.symm.trans (member A F hf U hv).2)

theorem total (A : Set Perm) : (∑ E∈classes A,E.card)=15 := by
  have all : (classes A).biUnion id=(univ.powersetCard 2 : Family) := by
    apply Finset.ext
    intro U
    rw [Finset.mem_biUnion,Finset.mem_powersetCard]
    constructor
    · rintro ⟨E,he,hu⟩
      exact ⟨subset_univ U,(member A E he U hu).1⟩
    · rintro ⟨_,sz⟩
      exact ⟨orbitEdges A U,of_pair A U sz,seed A U⟩
  calc
    _=((classes A).biUnion id).card := (card_biUnion (disjoint A)).symm
    _=_ := by rw [all,card_powersetCard,card_univ,Fintype.card_fin];decide

theorem act (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ a,cheap a → p a≤C) (fp : ∀ a,p a≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (E : Family) (he : E∈classes A) (U V : Edge) (u : U∈E) (v : V∈E) :
    ∃ w : List A,cost p w≤(E.card-1)*C+(E.card/2)*D ∧
      ∀ i∈U,(action A).evalFrom i w∈V := by
  classical
  have ov := (member A E he V v).2
  have cl (W : Edge) (hw : W∈E.erase U) : W.card=2 := (member A E he W (mem_erase.mp hw).2).1
  have cap : (E.erase U).card≤E.card-1 := (card_erase_of_mem u).le
  have room : 0<E.card := card_pos.mpr ⟨U,u⟩
  obtain ⟨w,wl,eq⟩ := ParamEdgeRoute.to_predicate A p cheap C D (E.card-1) cp fp chain V (·=U)
    (E.erase U) cl cap (fun W hw ne => mem_erase.mpr ⟨ne,ov ▸ hw⟩) ⟨U,ov ▸ u,rfl⟩
  refine ⟨w,by simpa [show E.card-1+1=E.card by omega] using wl,?_⟩
  exact fun i hi => (mem_pre _ _ _ _).mp (eq ▸ hi)

end OrbitPairClasses

/- The kernel graph argument of Rystsov and Araújo–Cameron, formulated for
positive permutation words and one gate. Point transitivity, connectivity
of this gate's kernel orbital and rank defect one suffice. -/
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

/- Pay once for each disjoint unordered-pair orbit. A singular gate exits the
current orbit; all motion inside it is priced in the positive alphabet. -/
namespace OrbitGateSweep
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth
open OrbitPairClasses

theorem forward (A : Set Perm) (g : A) (U : Edge) :
    orbitEdges A (U.image g.val)=orbitEdges A U := by
  have undo : back g (U.image g.val)=U := by simp [back,push,image_image,Function.comp_def]
  apply same A U _
  apply (back_iff U g _).mp
  rw [undo]
  exact seed A U

theorem next (A : Set Perm) (s : I → I)
    (sync : ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w)
    (X : Finset Family) (missing : ∃ F∈classes A,F∉X) :
    ∃ U : Edge,U.card=2 ∧ orbitEdges A U∉X ∧ ((U.image s).card≤1 ∨ orbitEdges A (U.image s)∈X) := by
  classical
  let W := DefectOneConnectivity.withGate (action A) s
  by_contra! stuck
  have safe (w : List (Option A)) (U : Edge) (uc : U.card=2) (out : orbitEdges A U∉X) :
      (U.image (fun z => W.evalFrom z w)).card=2 := by
    induction w generalizing U with
    | nil => simpa using uc
    | cons b w ih =>
      let V := U.image (fun z => W.step z b)
      have eq : U.image (fun z => W.evalFrom z (b::w))=V.image (fun z => W.evalFrom z w) := by
        simp [V,DFA.evalFrom_cons,image_image,Function.comp_def]
      rw [eq]
      cases b with
      | none =>
        have no := stuck U uc out
        have few : (U.image s).card≤2 := card_image_le.trans uc.le
        exact ih _ (by change (U.image s).card=2;omega) no.2
      | some b =>
        have c : V.card=2 := (card_image_of_injective _ b.val.injective).trans uc
        exact ih _ c (by change orbitEdges A (U.image b.val)∉X;rw [forward];exact out)
  obtain ⟨F,hf,out⟩ := missing
  obtain ⟨U,hu⟩ := nonempty A F hf
  obtain ⟨uc,eq⟩ := member A F hf U hu
  obtain ⟨i,j,ne,huv⟩ := card_eq_two.mp uc
  obtain ⟨w,hit⟩ := sync i j
  have bad := safe w U uc (eq ▸ out)
  rw [huv] at bad
  change W.evalFrom i w=W.evalFrom j w at hit
  simpa [hit] using bad

def charge (C D H : ℕ) (F : Family) := (F.card-1)*C+(F.card/2)*D+H

theorem sweep {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q)
    (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ b,cheap b → p b≤C) (fp : ∀ b,p b≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (sync : ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w) :
    ∀ U : Edge,U.card=2 → ∃ w : List α,w.length≤∑ E∈classes A,charge C D h.length E ∧
      (U.image (fun i => M.evalFrom (e i) w)).card≤1 := by
  classical
  let costF := charge C D h.length
  let paid (F : Family) (n : ℕ) := ∀ U∈F,∃ w : List α,w.length≤n ∧ (U.image (fun i => M.evalFrom (e i) w)).card≤1
  have step (X : Finset Family) (old : ∀ F∈X,paid F (∑G∈X,costF G)) (V : Edge) (vc : V.card=2)
      (out : orbitEdges A V∉X) (link : (V.image s).card≤1 ∨ orbitEdges A (V.image s)∈X) :
      ∀ F∈insert (orbitEdges A V) X,paid F (∑G∈insert (orbitEdges A V) X,costF G) := by
    let E := orbitEdges A V
    let T := V.image s
    let B := ∑G∈X,costF G
    have endword : ∃ z : List α,z.length≤B ∧ (T.image (fun i => M.evalFrom (e i) z)).card≤1 := by
      rcases link with lo|good
      · exact ⟨[],by simp,card_image_le.trans lo⟩
      · exact old _ good T (seed _ _)
    obtain ⟨z,zl,last⟩ := endword
    intro F hF
    rw [sum_insert out]
    rcases mem_insert.mp hF with rfl|previous
    · intro U hu
      obtain ⟨w,wl,land⟩ := act A p cheap C D cp fp chain E (of_pair A V vc) U V hu (seed _ _)
      obtain ⟨u,ul,ac⟩ := raw w
      refine ⟨(u++h)++z,?_,?_⟩
      · simp only [List.length_append]
        change _≤(E.card-1)*C+(E.card/2)*D+h.length+B
        omega
      · apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans last
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have hv := land i hi
        refine mem_image.mpr ⟨s ((action A).evalFrom i w),mem_image_of_mem _ hv,?_⟩
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,ac,gate]
    · intro U hu
      obtain ⟨w,wl,res⟩ := old F previous U hu
      exact ⟨w,by omega,res⟩
  have finish (fuel : ℕ) : ∀ X : Finset Family,X⊆classes A → (classes A).card-X.card≤fuel →
      (∀ F∈X,paid F (∑G∈X,costF G)) → ∀ F∈classes A,paid F (∑G∈classes A,costF G) := by
    induction fuel with
    | zero =>
      intro X sub fuel old
      have eq : X=classes A := eq_of_subset_of_card_le sub (by omega)
      exact eq ▸ old
    | succ fuel ih =>
      intro X sub bound old
      by_cases done : classes A⊆X
      · exact (le_antisymm sub done : X=classes A) ▸ old
      obtain ⟨V,vc,out,link⟩ := next A s sync X (by simpa only [Finset.not_subset] using done)
      apply ih (insert (orbitEdges A V) X) (insert_subset (of_pair A _ vc) sub)
      · rw [card_insert_of_notMem out];omega
      · exact step X old V vc out link
  have all := finish (classes A).card ∅ (empty_subset _) (by simp) (by simp)
  exact fun U uc => all _ (of_pair A U uc) U (seed _ _)

end OrbitGateSweep

/- At most three edge orbits on six labels cost at most twelve cheap
moves, seven possible price increments, and three singular gates. -/
namespace ThreeOrbitTail
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth OrbitPairClasses

theorem price (A : Set Perm) (C D h H : ℕ) (bound : (classes A).card≤3) (ch : C≤H) (cheapH : h≤H) :
    (∑ F∈classes A,OrbitGateSweep.charge C D h F)≤12*C+7*D+3*H := by
  have tot := OrbitPairClasses.total A
  have count : (∑ F∈classes A,(F.card-1))+(classes A).card=15 := by
    have eq (F : Family) (hf : F∈classes A) : F.card-1+1=F.card := by
      have := card_pos.mpr (OrbitPairClasses.nonempty A F hf)
      omega
    have t := sum_congr (s₁:=classes A) (s₂:=classes A) rfl eq
    simpa [sum_add_distrib,tot] using t
  have halves : (∑ F∈classes A,(F.card/2))≤7 := by
    have b := sum_le_sum (s:=classes A) (fun F _ => (show 2*(F.card/2)≤F.card by omega))
    rw [←Finset.mul_sum,tot] at b;omega
  have pay := Nat.mul_le_mul_right D halves
  simp only [OrbitGateSweep.charge,sum_add_distrib,←Finset.sum_mul,sum_const,smul_eq_mul]
  have rem : (∑ F∈classes A,(F.card-1))=15-(classes A).card := by omega
  rw [rem]
  interval_cases t : (classes A).card <;> norm_num <;> omega

theorem after_pair {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    (low : (univ.image (fun q => M.evalFrom q v)).card≤2) (B : ℕ)
    (cheapPair : ∀ R : Edge,R.card=2 → ∃ z : List α,z.length≤B ∧ (R.image (fun i => M.evalFrom (e i) z)).card≤1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤v.length+1+B := by
  classical
  let R := univ.image (fun q => c (M.evalFrom q v))
  have eq : R=(univ.image (fun q => M.evalFrom q v)).image c := by simp [R,image_image,Function.comp_def]
  have sz : R.card≤2 := eq ▸ card_image_le.trans low
  have get : ∃ z : List α,z.length≤B ∧ (R.image (fun i => M.evalFrom (e i) z)).card≤1 := by
    by_cases one : R.card≤1
    · exact ⟨[],by simp,card_image_le.trans one⟩
    · exact cheapPair R (by omega)
  obtain ⟨z,hl,last⟩ := get
  let w := (v++[a])++z
  have eval (q : Q) : M.evalFrom q w=M.evalFrom (e (c (M.evalFrom q v))) z := by
    simp [w,DFA.evalFrom_of_append,entry]
  have inside (q : Q) : M.evalFrom q w∈R.image (fun i => M.evalFrom (e i) z) := by
    rw [eval]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ q))
  exact ⟨w,⟨M.evalFrom M.start w,fun q => card_le_one.mp last _ (inside q) _ (inside M.start)⟩,by simp [w];omega⟩

end ThreeOrbitTail

/- An edge orbit on six transitive labels has three times its common degree
many edges. Each matching class has exactly three edges. -/
namespace OrbitDegrees
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges
open OrbitPairClasses

theorem incidence (E : Family) (valid : ∀ U∈E,U.card=2) (x : I) :
    (E.filter (fun U => x∈U)).card=(nb E x).card := by
  classical
  let pair (y : I) : Edge := {x,y}
  have eq : E.filter (fun U => x∈U)=(nb E x).image pair := by
    ext U
    constructor
    · intro h
      obtain ⟨e,mem⟩ := mem_filter.mp h
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (valid U e)
      rcases (show x=i ∨ x=j by simpa using mem) with rfl|rfl
      · exact mem_image.mpr ⟨j,(mem_nb _ _ _).mpr ⟨ne,e⟩,rfl⟩
      · exact mem_image.mpr ⟨i,(mem_nb _ _ _).mpr ⟨ne.symm,by simpa [Finset.pair_comm] using e⟩,Finset.pair_comm _ _⟩
    · intro h;obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨((mem_nb _ _ _).mp hy).2,by simp [pair]⟩
  rw [eq,card_image_of_injOn]
  intro y hy z hz same
  have mem : y∈pair z := same ▸ (show y∈pair y by simp [pair])
  exact (show y=x ∨ y=z by simpa [pair] using mem).resolve_left ((mem_nb _ _ _).mp hy).1.symm

theorem grade (E : Family) (valid : ∀ U∈E,U.card=2) (d : ℕ) (reg : ∀ x,(nb E x).card=d) :
    E.card=3*d := by
  classical
  let r (U : Edge) (i : I) := i∈U
  have ct := Finset.card_mul_eq_card_mul r (s:=E) (t:=(univ : Finset I)) (m:=2) (n:=d)
    (fun U hu => by simpa [r,Finset.bipartiteAbove] using valid U hu)
    (fun i _ => (incidence _ valid i).trans (reg i))
  simp only [card_univ,Fintype.card_fin] at ct
  omega

theorem positive (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (E : Family) (cls : E∈classes A) :
    ∃ d,0<d ∧ (∀ x,(nb E x).card=d) ∧ E.card=3*d := by
  obtain ⟨K,hk,rfl⟩ := mem_image.mp cls
  obtain ⟨d,reg⟩ := regular A K reach
  have valid (U : Edge) (hu : U∈orbitEdges A K) := (EdgeOrbitSix.size A K U hu).trans (mem_powersetCard.mp hk).2
  have eq := grade _ valid d reg
  have pos := card_pos.mpr (show (orbitEdges A K).Nonempty from ⟨K,seed _ _⟩)
  exact ⟨d,by omega,reg,eq⟩

end OrbitDegrees

/- The union of two disjoint matchings on six labels admits an independent
triple. Its two independent sides are the unique partition into two triples. -/
namespace TwoMatchCut
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem neigh_union (A B : Family) (x : I) : nb (A∪B) x=nb A x∪nb B x := by
  ext y
  simp only [mem_union,mem_nb,Adj,mem_union]
  tauto

theorem eq_of_edges (A : Family) (one : ∀ x,(nb A x).card=1) (x y z : I)
    (xy : Adj A x y) (xz : Adj A x z) : y=z :=
  card_le_one.mp (one x).le _ ((mem_nb _ _ _).mpr xy) _ ((mem_nb _ _ _).mpr xz)

theorem bipart (A B : Family) (dis : Disjoint A B)
    (ma : ∀ x,(nb A x).card=1) (mb : ∀ x,(nb B x).card=1) :
    (∀ x,(nb (A∪B) x).card=2) ∧ ∃ T : Edge,T.card=3 ∧ Indep (A∪B) T := by
  classical
  let G := A∪B
  have deg (i : I) : (nb G i).card=2 := by
    have dd : Disjoint (nb A i) (nb B i) := by
      apply disjoint_left.mpr
      intro j ha hb
      exact disjoint_left.mp dis ((mem_nb _ _ _).mp ha).2 ((mem_nb _ _ _).mp hb).2
    rw [show G=A∪B from rfl,neigh_union,card_union_of_disjoint dd,ma,mb]
  refine ⟨deg,?_⟩
  have enter (i j : I) (e : Adj G i j) : Adj A i j ∨ Adj B i j := by
    obtain a|b := mem_union.mp e.2
    · exact Or.inl ⟨e.1,a⟩
    · exact Or.inr ⟨e.1,b⟩
  have triangle (a b c : I) (ab : Adj G a b) (bc : Adj G b c) (ca : Adj G c a) : False := by
    have abn := ab.1;have bcn := bc.1;have can := ca.1
    rcases enter _ _ ab with h|h <;> rcases enter _ _ bc with g|g <;> rcases enter _ _ ca with e|e
    all_goals first
      | exact can ((eq_of_edges A ma b a c (RegularSixEdges.symm.mp h) g).symm)
      | exact can ((eq_of_edges B mb b a c (RegularSixEdges.symm.mp h) g).symm)
      | exact abn ((eq_of_edges A ma c b a (RegularSixEdges.symm.mp g) e).symm)
      | exact abn ((eq_of_edges B mb c b a (RegularSixEdges.symm.mp g) e).symm)
      | exact bcn ((eq_of_edges A ma a c b (RegularSixEdges.symm.mp e) h).symm)
      | exact bcn ((eq_of_edges B mb a c b (RegularSixEdges.symm.mp e) h).symm)
  let a : I := 0
  let U : Edge := (insert a (nb G a))ᶜ
  have alo : a∉nb G a := fun h => ((mem_nb _ _ _).mp h).1 rfl
  have uc : U.card=3 := by rw [show U=(insert a (nb G a))ᶜ from rfl,card_compl,card_insert_of_notMem alo,deg,Fintype.card_fin]
  have noEdge (z : I) (hz : z∈U) : z≠a ∧ ¬Adj G a z := by simpa [U,mem_nb] using hz
  obtain ⟨u,v,uv,bad,hu,hv⟩ : ∃ u v : I,u≠v ∧ ¬Adj G u v ∧ u∈U ∧ v∈U := by
    by_contra! all
    obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp uc
    have incl (x : I) (xx : x∈({i,j,k}:Edge)) : x∈U := eq ▸ xx
    have step (x y : I) (n : x≠y) (hx : x∈U) (hy : y∈U) : Adj G x y := by by_contra no;exact all x y n no hx hy
    exact triangle i j k (step _ _ ij (incl i (by simp)) (incl j (by simp)))
      (step _ _ jk (incl j (by simp)) (incl k (by simp))) (step _ _ ik.symm (incl k (by simp)) (incl i (by simp)))
  obtain ⟨ua,au⟩ := noEdge _ hu
  obtain ⟨va,av⟩ := noEdge _ hv
  refine ⟨{a,u,v},by simp [ua.symm,va.symm,uv],?_⟩
  intro x hx y hy edge
  have xu : x=a ∨ x=u ∨ x=v := by simpa using hx
  have yu : y=a ∨ y=u ∨ y=v := by simpa using hy
  rcases xu with rfl|rfl|rfl <;> rcases yu with rfl|rfl|rfl <;> first
    | exact edge.1 rfl
    | exact au edge
    | exact av edge
    | exact bad edge
    | exact au (RegularSixEdges.symm.mp edge)
    | exact av (RegularSixEdges.symm.mp edge)
    | exact bad (RegularSixEdges.symm.mp edge)

end TwoMatchCut

/- Compression on an independent triple uses either the physical matching
color or one move to the side split by the rank-five gate. -/
namespace IndependentTriple
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem cross_all (E : Family) (valid : ∀ U∈E,U.card=2) (d : ℕ)
    (reg : ∀ x,(nb E x).card=d) (T : Edge) (tc : T.card=3) (free : Indep E T) : E⊆SmallEdgeRoute.cross T := by
  intro U hu
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (valid U hu)
  have opp := opposing E d reg T tc free x y ⟨ne,hu⟩
  by_cases hx : x∈T
  · exact SmallEdgeRoute.in_cross T hx (opp.mp hx)
  · have hy : y∈T := by by_contra h;exact hx (opp.mpr h)
    simpa [Finset.pair_comm] using SmallEdgeRoute.in_cross T hy hx

theorem matching (E : Family) (T : Edge) (tc : T.card=3) (free : Indep E T)
    (one : ∀ x,(nb E x).card=1) :
    ∃ c : I → T, Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ Adj E x y := by
  classical
  have opp := opposing E 1 one T tc free
  choose mate nb_eq using fun x : I => card_eq_one.mp (one x)
  have edge (x : I) : Adj E x (mate x) := (mem_nb _ _ _).mp (nb_eq x ▸ mem_singleton_self _)
  have uniq (x y : I) (h : Adj E x y) : y=mate x := by
    have mem := (mem_nb _ _ _).mpr h
    rwa [nb_eq x,mem_singleton] at mem
  have side (x : I) (hx : x∉T) : mate x∈T := by by_contra h;exact hx ((opp _ _ (edge x)).mpr h)
  let c (x : I) : T := if hx : x∈T then ⟨x,hx⟩ else ⟨mate x,side x hx⟩
  refine ⟨c,fun i => ⟨i.val,by simp [c,i.property]⟩,?_⟩
  intro x y eq
  have same := congrArg Subtype.val eq
  by_cases hx : x∈T <;> by_cases hy : y∈T <;> simp [c,hx,hy] at same
  · exact Or.inl same
  · exact Or.inr (same ▸ RegularSixEdges.symm.mp (edge y))
  · exact Or.inr (same ▸ edge x)
  · apply Or.inl
    have h1 := uniq (mate x) x (RegularSixEdges.symm.mp (edge x))
    have h2 := uniq (mate y) y (RegularSixEdges.symm.mp (edge y))
    rw [same] at h1;exact h1.trans h2.symm

theorem gate_side (T : Edge) (tc : T.card=3) (s : I → I) (rank : (univ.image s).card=5) :
    ∃ V : Edge,(V=T ∨ V=Tᶜ) ∧ V.image s≠T ∧ V.image s≠Tᶜ := by
  classical
  by_contra! all
  have decideSide (V : Edge) (hv : V=T ∨ V=Tᶜ) : V.image s=T ∨ V.image s=Tᶜ := by
    by_cases eq : V.image s=T
    · exact Or.inl eq
    · exact Or.inr (all V hv eq)
  have split : univ.image s=T.image s∪Tᶜ.image s := by rw [←image_union];simp
  have cc : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  rw [split] at rank
  rcases decideSide T (Or.inl rfl) with h|h <;>
    rcases decideSide Tᶜ (Or.inr rfl) with g|g <;>
    rw [h,g] at rank <;> try simp [tc,cc,union_comm] at rank
  all_goals omega

theorem swap_side (A : Set Perm) (K T : Edge) (tc : T.card=3)
    (free : Indep (orbitEdges A K) T) (d : ℕ) (reg : ∀ x,(nb (orbitEdges A K) x).card=d)
    (many : 2≤d) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j) :
    ∃ b : A,T.image b.val=Tᶜ := by
  classical
  have prop : T≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  obtain ⟨x,hx,b,out⟩ := WeightedBallGrowth.full_can_leave (action A) reach T (card_pos.mp (by omega)) prop
  have other : Indep (orbitEdges A K) (T.image b.val) := by
    rintro j hj t ht e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact free p hp q hq ((action_adj A K b p q).mp e)
  have c : (T.image b.val).card=3 := (card_image_of_injective _ b.val.injective).trans tc
  obtain same|diff := only_sides _ d reg many T _ tc c free other
  · exact (out (same ▸ mem_image_of_mem b.val hx)).elim
  · exact ⟨b,diff⟩

end IndependentTriple

/- Three different invariant perfect matchings use all nine edges across the
two independent sides of the first two. Any fourth edge orbit is disconnected. -/
namespace ThreeMatchObstruction
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges OrbitPairClasses

theorem crossing (E : Family) (one : ∀ i,(nb E i).card=1) (T : Edge) (tr : T.card=3) :
    ∃ U∈E,U∈SmallEdgeRoute.cross T := by
  classical
  by_contra! closed
  have matchIn (i : I) (hi : i∈T) : ∃ j∈T,Adj E i j := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<(nb E i).card by rw [one];decide)
    have adj := (mem_nb _ _ _).mp hj
    by_cases jt : j∈T
    · exact ⟨j,jt,adj⟩
    · exact (closed _ adj.2 (SmallEdgeRoute.in_cross T hi jt)).elim
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨j,hj,ij⟩ := matchIn i hi
  obtain ⟨k,hk,ki,kj⟩ : ∃ k∈T,k≠i ∧ k≠j := by
    by_contra! none
    have sub : T⊆{i,j} := by intro z hz;by_cases e : z=i;simpa [e];exact mem_insert_of_mem (mem_singleton.mpr (none z hz e))
    have b := card_le_card sub
    rw [card_pair ij.1] at b;omega
  have eq : T={i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj,hk])
    rw [tr,card_insert_of_notMem (by simp [ij.1,ki.symm]),card_pair kj.symm]
  obtain ⟨z,hz,kz⟩ := matchIn k hk
  have loc : z=i ∨ z=j ∨ z=k := by simpa [eq] using hz
  rcases loc with rfl|rfl|rfl
  · exact kj (TwoMatchCut.eq_of_edges E one z k j (RegularSixEdges.symm.mp kz) ij)
  · exact ki (TwoMatchCut.eq_of_edges E one z k i (RegularSixEdges.symm.mp kz) (RegularSixEdges.symm.mp ij))
  · exact kz.1 rfl

theorem permSide (A : Set Perm) (E F : Family) (eo : E∈classes A) (fo : F∈classes A)
    (deg : ∀ x,(nb (E∪F) x).card=2) (T : Edge) (tr : T.card=3) (free : Indep (E∪F) T)
    (b : A) : T.image b.val=T ∨ T.image b.val=Tᶜ := by
  obtain ⟨K,_,rfl⟩ := mem_image.mp eo
  obtain ⟨L,_,rfl⟩ := mem_image.mp fo
  have pull (i j : I) (e : Adj (orbitEdges A K∪orbitEdges A L) (b.val i) (b.val j)) :
      Adj (orbitEdges A K∪orbitEdges A L) i j := by
    rcases mem_union.mp e.2 with h|h
    · have a := (action_adj A K b i j).mp ⟨e.1,h⟩
      exact ⟨a.1,mem_union_left _ a.2⟩
    · have a := (action_adj A L b i j).mp ⟨e.1,h⟩
      exact ⟨a.1,mem_union_right _ a.2⟩
  apply only_sides _ 2 deg (by decide) T _ tr ((card_image_of_injective _ b.val.injective).trans tr) free
  rintro i hi j hj e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  exact free _ hr _ hq (pull _ _ e)

theorem all_cross (A : Set Perm) (T : Edge)
    (inv : ∀ b : A,T.image b.val=T ∨ T.image b.val=Tᶜ)
    (E : Family) (he : E∈classes A) (hit : ∃ U∈E,U∈SmallEdgeRoute.cross T) :
    E⊆SmallEdgeRoute.cross T := by
  classical
  have backCross (b : A) (K : Edge) (hK : K∈SmallEdgeRoute.cross T) : back b K∈SmallEdgeRoute.cross T := by
    obtain ⟨x,hx,r⟩ := mem_biUnion.mp hK
    obtain ⟨y,hy,rfl⟩ := mem_image.mp r
    have key (z : I) : z∈T.image b.val ↔ b.val.symm z∈T := by
      constructor
      · intro h;obtain ⟨u,hu,rfl⟩ := mem_image.mp h;simpa using hu
      · exact fun h => mem_image.mpr ⟨b.val.symm z,h,b.val.apply_symm_apply _⟩
    have ghost : back b ({x,y}:Edge)={b.val.symm x,b.val.symm y} := by simp [back,push]
    rw [ghost]
    obtain side|side := inv b
    · rw [side] at key
      exact SmallEdgeRoute.in_cross T ((key _).mp hx) (fun t => (mem_compl.mp hy) ((key _).mpr t))
    · rw [side] at key
      have xx : b.val.symm x∉T := fun t => (mem_compl.mp ((key _).mpr t)) hx
      have yy : b.val.symm y∈T := (key _).mp hy
      simpa [Finset.pair_comm] using SmallEdgeRoute.in_cross T yy xx
  obtain ⟨K,hk,cr⟩ := hit
  have eq := (member A E he K hk).2
  intro V hv
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp (show V∈orbitEdges A K from eq ▸ hv)
  clear hv
  induction w with
  | nil => simpa using cr
  | cons b w ih => rw [pre_cons];exact backCross b _ ih

theorem separate (A : Set Perm) (E F G : Family) (eo : E∈classes A) (fo : F∈classes A) (go : G∈classes A)
    (ef : E≠F) (eg : E≠G) (fg : F≠G)
    (me : ∀ i,(nb E i).card=1) (mf : ∀ i,(nb F i).card=1) (mg : ∀ i,(nb G i).card=1) :
    ∃ T : Edge,T.card=3 ∧ SmallEdgeRoute.cross T⊆E∪F∪G := by
  have dis := OrbitPairClasses.disjoint A
  have d1 : Disjoint E F := dis eo fo ef
  have d2 : Disjoint E G := dis eo go eg
  have d3 : Disjoint F G := dis fo go fg
  obtain ⟨deg,T,tr,free⟩ := TwoMatchCut.bipart E F d1 me mf
  have valid (U : Edge) (hu : U∈E∪F) : U.card=2 := by
    rcases mem_union.mp hu with h|h
    · exact (member A E eo U h).1
    · exact (member A F fo U h).1
  have first := IndependentTriple.cross_all (E∪F) valid 2 deg T tr free
  have third := all_cross A T (permSide A E F eo fo deg T tr free) G go (crossing G mg T tr)
  have stored : E∪F∪G⊆SmallEdgeRoute.cross T := union_subset first third
  have ct (X : Family) (h : X∈classes A) (deg : ∀ i,(nb X i).card=1) : X.card=3 :=
    OrbitDegrees.grade X (fun U hu => (member A X h U hu).1) 1 deg
  refine ⟨T,tr,?_⟩
  apply le_of_eq (eq_of_subset_of_card_le stored ?_).symm
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d2,d3⟩),card_union_of_disjoint d1,ct _ eo me,ct _ fo mf,ct _ go mg]
  exact SmallEdgeRoute.cross_bound T tr

end ThreeMatchObstruction

/- A connected two-point orbit on six transitive labels leaves at most
two other pair orbits. Three matching orbits would disconnect it. -/
namespace ConnectedClassCount
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges OrbitPairClasses

def Connected (E : Family) : Prop :=
  ∀ U : Edge,U.Nonempty → U≠univ → ∃ x∈U,∃ y∉U,Adj E x y

theorem many (E : Family) (valid : ∀ U∈E,U.card=2) (non : E.Nonempty)
    (connected : Connected E) (d : ℕ) (positive : 0<d) (reg : ∀ x,(nb E x).card=d) : 2≤d := by
  by_contra! lo
  have one (x : I) : (nb E x).card=1 := by rw [reg];omega
  obtain ⟨K,hk⟩ := non
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (valid K hk)
  have proper : ({i,j}:Edge)≠univ := by intro eq;have sz := card_pair ij;rw [eq,card_univ,Fintype.card_fin] at sz;omega
  obtain ⟨x,hx,y,hy,adj⟩ := connected {i,j} (by simp) proper
  have ab : Adj E i j := ⟨ij,hk⟩
  rcases (show x=i ∨ x=j by simpa using hx) with rfl|rfl
  · exact hy (by rw [TwoMatchCut.eq_of_edges E one x y j adj ab];simp)
  · exact hy (by rw [TwoMatchCut.eq_of_edges E one x y i adj (RegularSixEdges.symm.mp ab)];simp)

theorem count (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (E : Family) (eo : E∈classes A) (connected : Connected E) : (classes A).card≤3 := by
  classical
  by_contra! large
  let R := (classes A).erase E
  have rc : R.card+1=(classes A).card := card_erase_add_one eo
  obtain ⟨W,sw,sz⟩ := exists_subset_card_eq (show 3≤R.card by omega)
  obtain ⟨F,G,H,fg,fh,gh,eq⟩ := card_eq_three.mp sz
  have ff : F∈R := sw (eq ▸ (by simp))
  have gg : G∈R := sw (eq ▸ (by simp))
  have hh : H∈R := sw (eq ▸ (by simp))
  obtain ⟨fe,fo⟩ := mem_erase.mp ff
  obtain ⟨ge,go⟩ := mem_erase.mp gg
  obtain ⟨he,ho⟩ := mem_erase.mp hh
  obtain ⟨d,dp,de,dsize⟩ := OrbitDegrees.positive A reach E eo
  obtain ⟨a,ap,da,asize⟩ := OrbitDegrees.positive A reach F fo
  obtain ⟨b,bp,db,bsize⟩ := OrbitDegrees.positive A reach G go
  obtain ⟨c,cp,dc,csize⟩ := OrbitDegrees.positive A reach H ho
  have big := many E (fun U hu => (member A E eo U hu).1) (nonempty A E eo) connected d dp de
  have subset : ({E,F,G,H} : Finset Family)⊆classes A := by simp [insert_subset_iff,eo,fo,go,ho]
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun U : Family => U.card) subset (by simp)
  rw [OrbitPairClasses.total] at bound
  simp only [sum_insert (show E∉({F,G,H}:Finset Family) by simp [fe.symm,ge.symm,he.symm]),
    sum_insert (show F∉({G,H}:Finset Family) by simp [fg,fh]),sum_insert (show G∉({H}:Finset Family) by simp [gh]),sum_singleton] at bound
  have ea : a=1 := by omega
  have eb : b=1 := by omega
  have ec : c=1 := by omega
  obtain ⟨T,tc,across⟩ := ThreeMatchObstruction.separate A F G H fo go ho fg fh gh
    (ea ▸ da) (eb ▸ db) (ec ▸ dc)
  have proper : T≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at tc;omega
  obtain ⟨x,hx,y,hy,edge⟩ := connected T (card_pos.mp (by omega)) proper
  have inall := across (SmallEdgeRoute.in_cross T hx hy)
  rcases mem_union.mp inall with h|h
  · rcases mem_union.mp h with h|h
    · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo fo fe.symm) edge.2 h
    · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo go ge.symm) edge.2 h
  · exact disjoint_left.mp (OrbitPairClasses.disjoint A eo ho he.symm) edge.2 h

theorem synchronize (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (s : I → I) (rank : (univ.image s).card=5) (x y : I) (xy : x≠y) (hit : s x=s y)
    (connected : Connected (orbitEdges A {x,y})) :
    ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w := by
  apply DefectOneConnectivity.merge (action A) s (fun a => a.val.injective) reach (by rw [rank,Fintype.card_fin]) x y xy hit
  intro T tn tp
  obtain ⟨i,hi,j,hj,ed⟩ := connected T tn tp
  obtain ⟨w,eq⟩ := (mem_orb _ _ _).mp ed.2
  refine ⟨i,hi,j,hj,w,?_⟩
  have sub : ({(action A).evalFrom i w,(action A).evalFrom j w}:Edge)⊆{x,y} := by
    apply insert_subset_iff.mpr
    exact ⟨(mem_pre _ _ _ _).mp (eq ▸ (show i∈({i,j}:Edge) by simp)),
      singleton_subset_iff.mpr ((mem_pre _ _ _ _).mp (eq ▸ (show j∈({i,j}:Edge) by simp)))⟩
  apply eq_of_subset_of_card_le sub
  obtain ⟨g,hg⟩ := eval_perm A w
  rw [card_pair xy,hg,hg,card_pair (g.injective.ne ed.1)]

end ConnectedClassCount

/- A regular six-point orbit graph with an independent triple supplies three
physical colors.  A collision of colors is either a true equality or an edge
of the full orbit graph.  The matching need not be fixed by the return menu. -/
namespace RegularMatchProjection
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem color (E : Family) (T : Edge) (tr : T.card=3) (free : Indep E T)
    (d : ℕ) (pos : 0<d) (reg : ∀ x,(nb E x).card=d) :
    ∃ block : I → T, Function.Surjective block ∧ ∀ x y,block x=block y → x=y ∨ Adj E x y := by
  classical
  let nbr (i : T) := nb E i.val
  have hall (s : Finset T) : s.card≤(s.biUnion nbr).card := by
    let X : Edge := s.image Subtype.val
    let U : Edge := s.biUnion nbr
    have each (x : I) (hx : x∈X) : U.bipartiteAbove (Adj E) x=nb E x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      ext y
      rw [mem_bipartiteAbove,mem_nb,and_iff_right_iff_imp]
      exact fun e => mem_biUnion.mpr ⟨i,hi,(mem_nb _ _ _).mpr e⟩
    have some (y : I) : X.bipartiteBelow (Adj E) y⊆nb E y := by
      intro x hx
      exact (mem_nb _ _ _).mpr (RegularSixEdges.symm.mp (mem_filter.mp hx).2)
    have counted := Finset.card_mul_le_card_mul (Adj E) (s:=X) (t:=U) (m:=d) (n:=d)
      (fun x hx => (by rw [each x hx,reg] : d≤_)) (fun y _ => (card_le_card (some y)).trans (reg y).le)
    have bound := Nat.le_of_mul_le_mul_right counted pos
    simpa [X,U,card_image_of_injective _ Subtype.val_injective] using bound
  obtain ⟨f,inj,nf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have adjacent (i : T) : Adj E i.val (f i) := (mem_nb _ _ _).mp (nf i)
  have outside (i : T) : f i∈Tᶜ := mem_compl.mpr ((opposing E d reg T tr free _ _ (adjacent i)).mp i.property)
  let g (i : T) : ↥Tᶜ := ⟨f i,outside i⟩
  have gi : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  have counts : Fintype.card T=Fintype.card ↥Tᶜ := by rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,tr]
  let e : T ≃ ↥Tᶜ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨gi,counts⟩)
  let block (x : I) : T := if hx : x∈T then ⟨x,hx⟩ else e.symm ⟨x,mem_compl.mpr hx⟩
  refine ⟨block,fun i => ⟨i.val,by simp [block,i.property]⟩,?_⟩
  have matchEdge (y : ↥Tᶜ) : Adj E (e.symm y).val y.val := by
    have hh : f (e.symm y)=y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact hh ▸ adjacent (e.symm y)
  intro x y h
  by_cases hx : x∈T <;> by_cases hy : y∈T <;> simp [block,hx,hy] at h
  · exact Or.inl h
  · have eq : x=(e.symm ⟨y,mem_compl.mpr hy⟩).val := congrArg Subtype.val h
    exact Or.inr (eq ▸ matchEdge ⟨y,mem_compl.mpr hy⟩)
  · have eq : (e.symm ⟨x,mem_compl.mpr hx⟩).val=y := congrArg Subtype.val h
    exact Or.inr (eq ▸ RegularSixEdges.symm.mp (matchEdge ⟨x,mem_compl.mpr hx⟩))
  · exact Or.inl h

end RegularMatchProjection

/- A physical word of length at most n-1 moves any independent triple of a
positive regular six-point orbit graph to a true rank drop or to an actual
triple containing an orbit edge. -/
namespace PhysicalTripleEntry
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem enter {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (E : Family) (d : ℕ) (pos : 0<d)
    (reg : ∀ x,(nb E x).card=d) (T : Edge) (tr : T.card=3) (free : Indep E T) :
    ∃ (w : List α) (W : Edge),w.length≤Fintype.card Q-1 ∧ W.card≤3 ∧
      Lands M e T w W ∧ (W.card≤2 ∨ ∃ U∈E,U⊆W) := by
  classical
  obtain ⟨block,bon,only⟩ := RegularMatchProjection.color E T tr free d pos reg
  let er (t : T) := e t.val
  let cr (q : Q) := block (c q)
  have sr : Function.Surjective cr := bon.comp onto
  have nt : Fintype.card T=3 := (Fintype.card_coe _).trans tr
  have enough : 3≤Fintype.card Q := by
    have := Fintype.card_le_of_surjective _ sr
    omega
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs cr sr er (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩ := bad
  let row (k : I) := c (M.evalFrom (e k) v)
  let W := T.image row
  have act (k : I) : M.evalFrom (e k) (v++[a])=e (row k) := by simpa [row,DFA.evalFrom_of_append] using entry (M.evalFrom (e k) v)
  have land : Lands M e T (v++[a]) W := fun k hk => ⟨row k,mem_image_of_mem _ hk,act k⟩
  have tw : W.card≤3 := card_image_le.trans tr.le
  refine ⟨v++[a],W,by simp;omega,tw,land,?_⟩
  have valne : i.val≠j.val := fun eq => diff (Subtype.ext eq)
  rcases only (row i.val) (row j.val) same with eq|edge
  · exact Or.inl (loses row T tr.le i.val j.val i.property j.property valne eq)
  · refine Or.inr ⟨{row i.val,row j.val},edge.2,?_⟩
    exact insert_subset_iff.mpr ⟨mem_image_of_mem _ i.property,singleton_subset_iff.mpr (mem_image_of_mem _ j.property)⟩

end PhysicalTripleEntry

/- A disconnected regular edge orbit of degree at least two consists of two
triangles. At degree one it is a perfect matching. -/
namespace DisconnectedOrbit
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges WeightedBallGrowth OrbitPairClasses TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem triangles (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (many : 2≤d)
    (disc : ¬ConnectedClassCount.Connected E) :
    d=2 ∧ ∀ W : Edge,W.card=3 → ∃ x∈W,∃ y∈W,Adj E x y := by
  classical
  unfold ConnectedClassCount.Connected at disc
  push Not at disc
  obtain ⟨T,inh,proper,none⟩ := disc
  have outside : Tᶜ.Nonempty := by by_contra! eq;apply proper;simpa using congrArg (fun Z : Edge => Zᶜ) eq
  have closed (i j : I) (e : Adj E i j) : i∈T ↔ j∈T := by
    constructor
    · intro hi;by_contra n;exact none i hi j n e
    · intro hj;by_contra n;exact none j hj i n (RegularSixEdges.symm.mp e)
  have own (S : Edge) (side : S=T ∨ S=Tᶜ) (i : I) (hi : i∈S) : insert i (nb E i)⊆S := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    have eq := closed i j ((mem_nb _ _ _).mp hj)
    rcases side with rfl|rfl
    · exact eq.mp hi
    · exact mem_compl.mpr (fun h => (mem_compl.mp hi) (eq.mpr h))
  have count (i : I) : (insert i (nb E i)).card=d+1 := by
    rw [card_insert_of_notMem (fun h => ((mem_nb _ _ _).mp h).1 rfl),reg]
  obtain ⟨a,ha⟩ := inh
  obtain ⟨b,hb⟩ := outside
  have l := card_le_card (own T (.inl rfl) a ha)
  have r := card_le_card (own Tᶜ (.inr rfl) b hb)
  rw [count] at l r
  have sum := card_add_card_compl T
  simp only [Fintype.card_fin] at sum
  have ds : d=2 := by omega
  refine ⟨ds,?_⟩
  have inside (S : Edge) (side : S=T ∨ S=Tᶜ) (i j : I) (hi : i∈S) (hj : j∈S) (ne : i≠j) : Adj E i j := by
    have sz : S.card=3 := by rcases side with rfl|rfl <;> omega
    have eq : insert i (nb E i)=S := eq_of_subset_of_card_le (own S side i hi) (by rw [sz,count,ds])
    have h := mem_insert.mp (show j∈insert i (nb E i) from eq ▸ hj)
    exact (mem_nb _ _ _).mp (h.resolve_left ne.symm)
  intro W wc
  have either : 1<(W∩T).card ∨ 1<(W∩Tᶜ).card := by
    have div : W∩T∪(W∩Tᶜ)=W := by ext x;simp;tauto
    have hd := card_union_le (W∩T) (W∩Tᶜ)
    rw [div,wc] at hd
    omega
  have get (S : Edge) (side : S=T ∨ S=Tᶜ) (large : 1<(W∩S).card) : ∃ x∈W,∃ y∈W,Adj E x y := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp large
    exact ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,inside S side x y (mem_inter.mp hx).2 (mem_inter.mp hy).2 ne⟩
  exact either.elim (get T (.inl rfl)) (get Tᶜ (.inr rfl))

theorem compress {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ b,cheap b → p b≤C) (fp : ∀ b,p b≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i)) (x y : I) (xy : x≠y) (hit : s x=s y)
    (disc : ¬ConnectedClassCount.Connected (orbitEdges A {x,y})) (T : Edge) (tc : T.card≤3) :
    ∃ z : List α,z.length ≤ max (Fintype.card Q-1+2*C+D) (5*C+3*D)+h.length ∧
      (T.image (fun i => M.evalFrom (e i) z)).card≤2 := by
  classical
  by_cases low : T.card≤2
  · exact ⟨[],by simp,card_image_le.trans low⟩
  have tr : T.card=3 := by omega
  let K : Edge := {x,y}
  let E := orbitEdges A K
  have ec := of_pair A K (card_pair xy)
  obtain ⟨d,pos,reg,ct⟩ := OrbitDegrees.positive A reach E ec
  have finish (W : Edge) (wc : W.card≤3) (U : Edge) (eu : U∈E) (inW : U⊆W) :
      ∃ z : List α,z.length≤(E.card-1)*C+(E.card/2)*D+h.length ∧
        (W.image (fun i => M.evalFrom (e i) z)).card≤2 := by
    obtain ⟨w,wl,motion⟩ := OrbitPairClasses.act A p cheap C D cp fp chain E ec U K eu (seed A K)
    have eq : pre A K w=U := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (fun i hi => (mem_pre _ _ _ _).mpr (motion i hi))
      exact le_of_eq ((size A K _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans ((member A E ec U eu).1.trans (card_pair xy).symm).symm)
    obtain ⟨u,ul,ap⟩ := raw w
    exact ⟨u++h,by simp;omega,on_edge M e A x y xy h s gate hit W wc w u ap (eq ▸ inW)⟩
  by_cases enough : 2≤d
  · obtain ⟨ds,all⟩ := triangles E d reg enough disc
    obtain ⟨i,ii,j,jj,adj⟩ := all T tr
    obtain ⟨z,wl,ach⟩ := finish T tc {i,j} adj.2 (by simp [insert_subset_iff,ii,jj])
    have eq : E.card=6 := by omega
    rw [eq] at wl
    exact ⟨z,by simp at wl;omega,ach⟩
  have de : d=1 := by omega
  have sz : E.card=3 := by omega
  by_cases haveEdge : ∃ U∈E,U⊆T
  · obtain ⟨U,eu,ut⟩ := haveEdge
    obtain ⟨z,wl,ach⟩ := finish T tc U eu ut
    rw [sz] at wl
    exact ⟨z,by simp at wl;omega,ach⟩
  have valid (U : Edge) (hu : U∈E) : U.card=2 := (member A E ec U hu).1
  have free := (indep_iff E valid T).mpr haveEdge
  obtain ⟨u,W,ul,wc,land,final⟩ := PhysicalTripleEntry.enter M hs a e c onto entry E d pos reg T tr free
  obtain small|⟨U,eu,uw⟩ := final
  · have ach := glue M e T W u [] land (card_image_le.trans small)
    exact ⟨u,by omega,by simpa using ach⟩
  · obtain ⟨z,wl,ach⟩ := finish W wc U eu uw
    rw [sz] at wl
    exact ⟨u++z,by simp at wl ⊢;omega,glue M e T W u z land ach⟩

end DisconnectedOrbit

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

/- Complete a genuine rank-three prefix with one Pin sandwich and the
physical one-letter kernel pool. -/
namespace SixPairTail
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem finish {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤6) (u : List α)
    (three : (univ.image (fun q => M.evalFrom q u)).card≤3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤2*u.length+Fintype.card Q-2+((Fintype.card Q).choose 2-(4*Fintype.card Q-60))+1 := by
  classical
  obtain ⟨v,two,len⟩ : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤2 ∧
      v.length≤2*u.length+Fintype.card Q-2 := by
    by_cases small : (univ.image (fun q => M.evalFrom q u)).card≤2
    · exact ⟨u,small,by omega⟩
    obtain ⟨v,l,vl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v,by omega,by omega⟩
  obtain ⟨P,sub,sz,cheap⟩ := RankSixBalance.kernel_pool M a
  let E := univ.powersetCard 2 \ P
  have covers (x y : Q) (ne : M.step x a ≠ M.step y a) : {x,y}∈E := by
    have xy : x≠y := fun h => ne (congrArg (fun i => M.step i a) h)
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy⟩,?_⟩
    intro h
    have low := cheap _ h
    apply ne
    exact card_le_one.mp low _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : x∈({x,y}:Finset Q)))
      _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : y∈({x,y}:Finset Q)))
  have cap : E.card≤(Fintype.card Q).choose 2-(4*Fintype.card Q-60) := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
    omega
  let S := univ.image (fun q => M.evalFrom q v)
  by_cases one : S.card≤1
  · exact ⟨v,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q v ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

end SixPairTail

/- Exact accounting for all pairs in six labelled fibers, including
the extra gain of two physical fibers of size at least six. -/
namespace ExactSixTail
open Finset PoolBalls SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem three_affine (b : ℕ) : 3*b≤b.choose 2+6 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<3
    · interval_cases b <;> decide
    · omega

theorem two_affine (b : ℕ) : 2*b≤b.choose 2+3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<2
    · interval_cases b <;> decide
    · omega

theorem large_affine (b : ℕ) (h : 6≤b) : 2*b+3≤b.choose 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 6+(t+1)=(6+t)+1 from by omega,Nat.choose_succ_succ (6+t) 1,Nat.choose_one_right]
    change 2*(6+t+1)+3≤6+t+(6+t).choose 2
    have c := ih (by omega)
    omega

theorem exact_kernel {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α)
    (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q)) :
    ∃ P : Finset (Finset Q), P⊆univ.powersetCard 2 ∧
      P.card=∑ i : I,((pool c {i}).card).choose 2 ∧
      (∑ i : I,(pool c {i}).card)=Fintype.card Q ∧
      ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let B (i : I) := pool c {i}
  let C (i : I) := (B i).powersetCard 2
  let P := univ.biUnion C
  have dis : ((univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr;intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    have xi : c x=i := mem_singleton.mp (mem_filter.mp (hi hx)).2
    have xj : c x=j := mem_singleton.mp (mem_filter.mp (hj hx)).2
    exact hij (xi.symm.trans xj)
  refine ⟨P,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change (univ.biUnion C).card=_
    rw [card_biUnion (by simpa using dis)]
    simp [C,B]
  · simpa [pool] using (sum_card_fiberwise_eq_card_filter (univ : Finset Q) (univ : Finset I) c)
  · intro S hS
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hS
    apply card_le_one.mpr
    rintro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    have qi : c q=i := mem_singleton.mp (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2
    have ti : c t=i := mem_singleton.mp (mem_filter.mp ((mem_powersetCard.mp hi).1 ht)).2
    change M.step q a=M.step t a
    rw [entry,entry,qi,ti]

theorem thirty (b : I → ℕ) (total : ∑ i,b i=22) :
    30≤∑ i,(b i).choose 2 := by
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => three_affine (b i))
  simp [← Finset.mul_sum,total,Finset.sum_add_distrib] at all
  omega

theorem thirty_eight (b : I → ℕ) (total : ∑ i,b i=22) (x y : I) (ne : x≠y)
    (hx : 6≤b x) (hy : 6≤b y) : 38≤∑ i,(b i).choose 2 := by
  classical
  let g (i : I) := if i=x then 6 else if i=y then 6 else 0
  have point (i : I) : 2*b i+g i≤(b i).choose 2+3 := by
    by_cases eq : i=x
    · subst i;have h := large_affine (b x) hx;simp [g];omega
    by_cases eq' : i=y
    · subst i;have h := large_affine (b y) hy;simp [g,ne.symm];omega
    simp [g,eq,eq',two_affine]
  have gs : ∑ i,g i=12 := by
    have repr (i : I) : g i=(if i=x then 6 else 0)+(if i=y then 6 else 0) := by
      by_cases e : i=x <;> by_cases f : i=y <;> simp_all [g]
    simp [repr,Finset.sum_add_distrib]
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => point i)
  simp [Finset.sum_add_distrib,←Finset.mul_sum,total,gs] at all
  omega

theorem finish {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (P : Finset (Finset Q)) (sub : P⊆univ.powersetCard 2)
    (cheap : ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1) (u : List α)
    (three : (univ.image (fun q => M.evalFrom q u)).card≤3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤2*u.length+Fintype.card Q-2+((Fintype.card Q).choose 2-P.card)+1 := by
  classical
  obtain ⟨v,two,len⟩ : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤2 ∧
      v.length≤2*u.length+Fintype.card Q-2 := by
    by_cases small : (univ.image (fun q => M.evalFrom q u)).card≤2
    · exact ⟨u,small,by omega⟩
    obtain ⟨v,l,vl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v,by omega,by omega⟩
  let E := univ.powersetCard 2 \ P
  have covers (x y : Q) (ne : M.step x a ≠ M.step y a) : {x,y}∈E := by
    have xy : x≠y := fun h => ne (congrArg (fun i => M.step i a) h)
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy⟩,?_⟩
    intro h
    have low := cheap _ h
    apply ne
    exact card_le_one.mp low _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : x∈({x,y}:Finset Q)))
      _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : y∈({x,y}:Finset Q)))
  have cap : E.card≤(Fintype.card Q).choose 2-P.card := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
  let S := univ.image (fun q => M.evalFrom q v)
  by_cases one : S.card≤1
  · exact ⟨v,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q v ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

end ExactSixTail

namespace TailTwentyOne
open Finset SixReturnMotion ExactSixTail
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem thirty (b : I → ℕ) (total : ∑ i,b i=21) :
    27≤∑ i,(b i).choose 2 := by
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => three_affine (b i))
  simp [← Finset.mul_sum,total,Finset.sum_add_distrib] at all
  omega

theorem thirty_eight (b : I → ℕ) (total : ∑ i,b i=21) (x y : I) (ne : x≠y)
    (hx : 6≤b x) (hy : 6≤b y) : 36≤∑ i,(b i).choose 2 := by
  classical
  let g (i : I) := if i=x then 6 else if i=y then 6 else 0
  have point (i : I) : 2*b i+g i≤(b i).choose 2+3 := by
    by_cases eq : i=x
    · subst i;have h := large_affine (b x) hx;simp [g];omega
    by_cases eq' : i=y
    · subst i;have h := large_affine (b y) hy;simp [g,ne.symm];omega
    simp [g,eq,eq',two_affine]
  have gs : ∑ i,g i=12 := by
    have repr (i : I) : g i=(if i=x then 6 else 0)+(if i=y then 6 else 0) := by
      by_cases e : i=x <;> by_cases f : i=y <;> simp_all [g]
    simp [repr,Finset.sum_add_distrib]
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => point i)
  simp [Finset.sum_add_distrib,←Finset.mul_sum,total,gs] at all
  omega

theorem from_two {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (P : Finset (Finset Q)) (sub : P⊆univ.powersetCard 2)
    (cheap : ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1) (u : List α)
    (two : (univ.image (fun q => M.evalFrom q u)).card≤2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤u.length+((Fintype.card Q).choose 2-P.card)+1 := by
  classical
  let E := univ.powersetCard 2 \ P
  have covers (x y : Q) (ne : M.step x a ≠ M.step y a) : {x,y}∈E := by
    have xy : x≠y := fun h => ne (congrArg (fun i => M.step i a) h)
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy⟩,?_⟩
    intro h
    have low := cheap _ h
    apply ne
    exact card_le_one.mp low _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : x∈({x,y}:Finset Q)))
      _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : y∈({x,y}:Finset Q)))
  have cap : E.card≤(Fintype.card Q).choose 2-P.card := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
  let S := univ.image (fun q => M.evalFrom q u)
  by_cases one : S.card≤1
  · exact ⟨u,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨u++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q u ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

end TailTwentyOne

/- With a transitive return menu and a two-orbit cheaper menu, concatenate
the labelled three-point prefix, the orbit-dependent edge route, and the
physical pair tail. -/
namespace SixGateEnd
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) (r5 : (univ.image (row M e c v)).card=5)
    (H B : ℕ) (hl : v.length+1≤H) (minH : l+1≤H)
    (connPrice : 3*v.length+4+3*(k+1)+4*(l+1) + (N-1)+2*(k+1)+3*(l+1)+H
                 +1+12*(l+1)+7*(k-l)+3*H≤B)
    (discPrice : 3*v.length+4+3*(k+1)+4*(l+1) + max (N-1+2*(l+1)+(k-l)) (5*(l+1)+3*(k-l))+H
                 +(N.choose 2-(3*N-36))+1≤B) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc] <;> omega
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
  have getPair (z : List α) (zt : (T.image (fun i => M.evalFrom (e i) z)).card≤2) :
      (univ.image (fun q => M.evalFrom q (u++z))).card≤2 := by
    apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans zt
    intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,eq⟩ := lands r
    exact mem_image.mpr ⟨i,hi,by rw [DFA.evalFrom_of_append,eq]⟩
  let K : EdgeOrbitSix.Edge := {x,y}
  by_cases conn : ConnectedClassCount.Connected (EdgeOrbitSix.orbitEdges A K)
  · have num := ConnectedClassCount.count A move (EdgeOrbitSix.orbitEdges A K) (OrbitPairClasses.of_pair A K (card_pair ne)) conn
    have merge := ConnectedClassCount.synchronize A move s r5 x y ne hit conn
    have pair := OrbitGateSweep.sweep M e A price cheap (l+1) (k-l) cp fp chain raw h s gate merge
    have hd : h.length≤H := by simpa [h] using hl
    have last := ThreeOrbitTail.price A (l+1) (k-l) h.length H num minH hd
    obtain ⟨color,ontoColor,tight⟩ := ColorBall.kernel A price ((k+1)+1*(l+1)) ((k+1)+2*(l+1)) ((k+1)+3*(l+1))
      (grow 1) (grow 2) (grow 3) (by omega) K (card_pair ne)
    obtain ⟨z,zl,zt⟩ := ColorPhysical.shorten M hs a e c onto entry A price _ raw h s gate x y ne hit color ontoColor tight T tc
    obtain ⟨w,hw,b⟩ := ThreeOrbitTail.after_pair M a e c entry (u++z) (getPair z zt) _ pair
    simp [n,h] at zl b last
    exact ⟨w,hw,by omega⟩
  · obtain ⟨z,zl,zt⟩ := DisconnectedOrbit.compress M hs a e c onto entry A price cheap (l+1) (k-l) cp fp chain move raw h s gate x y ne hit conn T tc
    obtain ⟨P,ps,pr,ts,fast⟩ := ExactSixTail.exact_kernel M a e c entry
    have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.three_affine (pool c {i}).card)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,ts,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at sum
    obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P ps fast (u++z) (getPair z zt)
    simp [n,h] at zl b
    exact ⟨w,hw,by omega⟩

end SixGateEnd

/- With a transitive return menu and a two-orbit cheaper menu, concatenate
the labelled three-point prefix, the orbit-dependent edge route, and the
physical pair tail. -/
namespace ColorRoute
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤4*v.length+5+5*(k+1)+7*(l+1)+(N-1)+(N.choose 2-(3*N-36))+1 := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc] <;> omega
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
  obtain ⟨color,ontoColor,tight⟩ := ColorBall.kernel A price ((k+1)+1*(l+1)) ((k+1)+2*(l+1)) ((k+1)+3*(l+1))
    (grow 1) (grow 2) (grow 3) (by omega) {x,y} (card_pair ne)
  obtain ⟨z,zl,zt⟩ := ColorPhysical.shorten M hs a e c onto entry A price _ raw h s gate x y ne hit color ontoColor tight T tc
  have pair : (univ.image (fun q => M.evalFrom q (u++z))).card≤2 := by
    apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans zt
    intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,eq⟩ := lands r
    exact mem_image.mpr ⟨i,hi,by rw [DFA.evalFrom_of_append,eq]⟩
  obtain ⟨P,ps,pr,ts,fast⟩ := ExactSixTail.exact_kernel M a e c entry
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.three_affine (pool c {i}).card)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,ts,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at sum
  obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P ps fast (u++z) pair
  simp [n] at ul b
  simp [n,h] at zl
  exact ⟨w,hw,by omega⟩

end ColorRoute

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

/- The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace SixteenLongOnly
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem ofPerm {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=16) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (einj : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (perm : ∀ v : List α,v.length≤6 → Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  classical
  have rad : Fintype.card Q<6+2*6 := by omega
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 6 := full_orbit M reach a e c einj entry 6 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤11 := by simp [n] at len;omega
  let ss := row M e c v
  have sz : (univ.image ss).card≤5 := by
    have up := (univ.image ss).card_le_univ
    by_contra! high
    have eq : (univ.image ss).card=(univ : Finset I).card := by simp at up ⊢;omega
    apply bad
    change Function.Injective ss
    exact (by simpa [Set.injOn_univ] using card_image_iff.mp eq : Function.Injective ss)
  by_cases few : (univ.image ss).card≤4
  · let t := a::(v++[a])
    have tr : (univ.image (fun q => M.evalFrom q t)).card≤4 := by
      have sub : univ.image (fun q => M.evalFrom q t) ⊆ (univ.image ss).image e := by
        intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
        exact mem_image.mpr ⟨ss (c r),mem_image_of_mem _ (mem_univ _),by simp [t,ss,row,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry]⟩
      exact (card_le_card sub).trans (card_image_le.trans few)
    obtain ⟨P,ps,pc,fast⟩ := RankSixBalance.kernel_pool M a
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) t tr P 1 ps (fun U hu => ⟨[a],by simp,fast U hu⟩)
    simp [t,n,rank,Nat.choose] at pc b
    exact ⟨w,hw,by omega⟩
  have rk : (univ.image (row M e c v)).card=5 := by change (univ.image ss).card=5;omega
  have allAt (k : ℕ) (hk : k≤6) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤6) (room : 16<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤6)
      (cap : 16<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k) (lh : l+1≤12)
      (c1 : 3*11+4+3*(k+1)+4*(l+1)+15+2*(k+1)+3*(l+1)+12+1+12*(l+1)+7*(k-l)+36≤225)
      (c2 : 3*11+4+3*(k+1)+4*(l+1)+max (15+2*(l+1)+(k-l)) (5*(l+1)+3*(k-l))+12+109≤225) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 :=
    SixGateEnd.bound M hs a e c onto entry 16 n (by decide) l k lk chain full v bad rk 12 225 (by omega) lh
      (by omega) (by norm_num [Nat.choose];omega)
  by_cases f4 : Full 4
  · exact route 4 4 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f4 (by decide) (by decide) (by decide)
  by_cases f5 : Full 5
  · exact route 3 5 (by decide) (inherited _ 4 _ (by decide) (by decide) (by decide) (by decide) f4) f5 (by decide) (by decide) (by decide)
  · exact route 1 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) fullmax (by decide) (by decide) (by decide)

end SixteenLongOnly

/- The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace LongSeventeen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=17) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤256) ∨
    (∃ t : List α,t.length≤8 ∧ (univ.image (fun q => M.evalFrom q t)).card≤5) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,einj ((entry q).symm.trans eq)⟩


  have rad : Fintype.card Q<6+2*6 := by omega
  by_cases perm : ∀ v : List α,v.length≤6 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    exact Or.inr ⟨a::(v++[a]),by simp;omega,five_image M a e c entry v bad⟩
  apply Or.inl
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 6 := full_orbit M reach a e c einj entry 6 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤12 := by simp [n] at len;omega
  have allAt (k : ℕ) (hk : k≤6) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤6) (room : 17<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤6)
      (cap : 17<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k)
      (budget : 4*12+5+5*(k+1)+7*(l+1)+16+122≤256) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤256 := by
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 17 n (by decide) l k lk chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  by_cases f4 : Full 4
  · exact route 4 4 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f4 (by decide)
  by_cases f5 : Full 5
  · exact route 4 5 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f5 (by decide)
  · exact route 2 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) fullmax (by decide)

end LongSeventeen

/- The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace LongEighteen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=18) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤282) ∨
    (∃ t : List α,t.length≤9 ∧ (univ.image (fun q => M.evalFrom q t)).card≤5) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,einj ((entry q).symm.trans eq)⟩


  have rad : Fintype.card Q<6+2*7 := by omega
  by_cases perm : ∀ v : List α,v.length≤7 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    exact Or.inr ⟨a::(v++[a]),by simp;omega,five_image M a e c entry v bad⟩
  apply Or.inl
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 7 := full_orbit M reach a e c einj entry 7 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤13 := by simp [n] at len;omega
  have allAt (k : ℕ) (hk : k≤7) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤7) (room : 18<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤7)
      (cap : 18<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k)
      (budget : 4*13+5+5*(k+1)+7*(l+1)+17+136≤282) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤282 := by
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 18 n (by decide) l k lk chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  by_cases f5 : Full 5
  · exact route 5 5 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f5 (by decide)
  by_cases f6 : Full 6
  · exact route 3 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) f6 (by decide)
  · exact route 1 7 (by decide) (inherited _ 6 _ (by decide) (by decide) (by decide) (by decide) f6) fullmax (by decide)

end LongEighteen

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


namespace SixWindow
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The one-step gap at sixteen states. The first lost rank costs at most
eight letters. Even if a crossing must wait one more step than a collision,
the first simultaneous exit still has four distinct charged layers. -/
theorem sixteen (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=16) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (safe : ∀ u : List α,u.length≤6 → 6≤(univ.image (fun q => M.evalFrom q u)).card) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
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
  let Good (k : ℕ) := ∀ v : List α,v.length≤k → Function.Injective (row M e c v)
  have four : Good 4 := by
    intro v vl
    by_contra bad
    have x := RankSixTwentyTwo.five_image M a e c entry v bad
    have y := safe (a::(v++[a])) (by simp;omega)
    omega
  by_cases all6 : Good 6
  · exact SixteenLongOnly.ofPerm M hs a rank n reach e c ei onto entry all6
  have first : ∃ k,4≤k ∧ k≤5 ∧ Good k ∧ ¬Good (k+1) := by
    by_cases five : Good 5
    · exact ⟨5,by decide,le_rfl,five,all6⟩
    · exact ⟨4,le_rfl,by decide,four,five⟩
  obtain ⟨k,lo,hi,faith,fail⟩ := first
  unfold Good at fail
  push Not at fail
  obtain ⟨v,vl,bad⟩ := fail
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  · have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 4 k lo (by omega) faith
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 16 n (by decide) 4 k lo chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have cut : BoundaryOutput.Result M 1 6 4 7 12 := by
    have z := SparseGate.boundary M reach e c ei onto [a] entry 3 k 5 (by omega) hi
      (by simp [I,n];omega) (by simp [I,n]) (by simp [I,n];omega) faith full v vl bad
    simpa [I,n] using z
  rcases cut with ⟨z,zr,zl⟩|⟨w,hw,one|two⟩
  · have five := RankSixTwentyTwo.five_image M a e c entry v bad
    obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) _ five z (by omega)
    simp [n] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

theorem late (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (N l k : ℕ) (n : Fintype.card Q=N) (ge : 6≤N) (lk : l≤k)
    (r2 : N<6+2*k) (r3 : N<6+3*l)
    (safe : ∀ u : List α,u.length≤k+2 → 6≤(univ.image (fun q => M.evalFrom q u)).card)
    (budget : 4*(N-6+1)+5+5*(k+1)+7*(l+1)+(N-1)+(N.choose 2-(3*N-36))+1≤(N-1)^2) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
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
  have faith (v : List α) (vl : v.length≤k) : Function.Injective (row M e c v) := by
    by_contra bad
    have x := RankSixTwentyTwo.five_image M a e c entry v bad
    have y := safe (a::(v++[a])) (by simp;omega)
    omega
  have full := full_orbit M reach a e c ei entry k (by omega) faith
  have chain := ThreePoolGrowth.no_chain M reach a e c ei entry l k lk (by omega) faith
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry N n ge l k lk chain full v bad
  simp [n,I] at len
  exact ⟨w,hw,by rw [n];omega⟩

end SixWindow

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

/- A first raw collision at depth at least six with fifteen physical states.
Beyond the usual three-pool bound, we use the remaining physical kernel
dimension to force the cheap menu to have at most two orbits. -/
namespace LateSix
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem fifteen {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=15) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (einj : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (perm : ∀ v : List α,v.length≤5 → Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤196 := by
  classical
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 5:=full_orbit M reach a e c einj entry 5 (by omega) perm
  obtain ⟨p,len,notp⟩:=short_fiber_collision M hs c onto e (by decide)
  have short : p.length≤10:=by simp [n] at len;omega
  let loss (j : ℕ) := ∃ u : List α,u.length=j ∧ ¬ Function.Injective (row M e c u)
  have found : ∃ j,loss j := ⟨p.length,p,rfl,notp⟩
  obtain ⟨v,vl,bad⟩:=Nat.find_spec found
  have vd : v.length≤10:=vl.le.trans ((Nat.find_min' found (show loss p.length from ⟨p,rfl,notp⟩)).trans short)
  have six : 6≤v.length:=by by_contra! le; exact bad (perm _ (by omega))
  have allAt (u : List α) (ul : u.length≤v.length-1) : Function.Injective (row M e c u):=by
    by_contra ne
    exact Nat.find_min found (show u.length<Nat.find found by omega) ⟨u,rfl,ne⟩
  let ss:=row M e c v
  have sz : (univ.image ss).card≤5:=by
    have up := (univ.image ss).card_le_univ
    by_contra! high
    have eq : (univ.image ss).card=(univ : Finset I).card := by simp at up ⊢;omega
    apply bad
    change Function.Injective ss
    exact (by simpa [Set.injOn_univ] using card_image_iff.mp eq : Function.Injective ss)
  by_cases few : (univ.image ss).card≤4
  · let t:=a::(v++[a])
    have tr : (univ.image (fun q => M.evalFrom q t)).card≤4:=by
      have sub : univ.image (fun q => M.evalFrom q t) ⊆ (univ.image ss).image e:=by
        intro q hq; obtain ⟨r,_,rfl⟩:=mem_image.mp hq
        exact mem_image.mpr ⟨ss (c r),mem_image_of_mem _ (mem_univ _),by simp [t,ss,row,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry]⟩
      exact (card_le_card sub).trans (card_image_le.trans few)
    obtain ⟨P,ps,pc,fast⟩:=RankSixBalance.kernel_pool M a
    obtain ⟨w,hw,b⟩:=pair_pool_reset M hs (by omega) t tr P 1 ps (fun U hu => ⟨[a],by simp,fast U hu⟩)
    simp [t,n,rank,Nat.choose] at pc b
    exact ⟨w,hw,by omega⟩
  have rk : (univ.image (row M e c v)).card=5:=by change (univ.image ss).card=5;omega
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k) (lh : l+1≤v.length+1)
      (c1 : 3*v.length+4+3*(k+1)+4*(l+1)+14+2*(k+1)+3*(l+1)+(v.length+1)+1+12*(l+1)+7*(k-l)+3*(v.length+1)≤196)
      (c2 : 3*v.length+4+3*(k+1)+4*(l+1)+max (14+2*(l+1)+(k-l)) (5*(l+1)+3*(k-l))+(v.length+1)+97≤196) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤196 :=
    SixGateEnd.bound M hs a e c onto entry 15 n (by decide) l k lk chain full v bad rk (v.length+1) 196 le_rfl lh
      (by omega) (by norm_num [Nat.choose];omega)
  by_cases huge : 10≤v.length
  · have chain := noChain M reach e c onto 1 5 (v.length-1) (by decide) (by omega) (by omega) allAt ⟨v,bad⟩
    exact route 1 5 (by decide) chain fullmax (by omega) (by omega) (by omega)
  by_cases f4 : Full 4
  · by_cases big : 8≤v.length
    · have chain := noChain M reach e c onto 3 4 (v.length-1) (by decide) (by omega) (by omega) allAt ⟨v,bad⟩
      exact route 3 4 (by decide) chain f4 (by omega) (by omega) (by omega)
    · have chain:=ThreePoolGrowth.no_chain M reach a e c einj entry 4 4 (by decide) (by omega)
          (fun w wl => perm _ (by omega))
      exact route 4 4 (by decide) chain f4 (by omega) (by omega) (by omega)
  · have chain:=TwoPoolInheritance.inherit M reach e c einj onto 2 4 5 (by decide) (by decide) (by omega) perm f4
    exact route 2 5 (by decide) chain fullmax (by omega) (by omega) (by omega)

end LateSix

namespace FifteenEarly
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (hs : M.IsSynchronizing)
variable (n : Fintype.card Q=15) (reach : ∀ x y, ∃ w : List α,M.evalFrom x w=y)
include hs n reach



theorem five (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (four : ∀ u : List α,u.length≤4 → Function.Injective (row M e c u))
    (v : List α) (vl : v.length≤5) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤196 := by
  classical
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ
  · have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 4 4 (by decide) (by omega) four
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 15 n (by decide) 4 4 (by decide) chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have cut := SparseGate.boundary M reach e c ei onto [a] entry 2 4 4 (by decide) (by decide)
    (by simp [I,n]) (by simp [I,n]) (by simp [I,n]) four full v vl bad
  have output : BoundaryOutput.Result M 1 6 3 6 11 := by simpa [I,n] using cut
  rcases output with ⟨u,ru,ul⟩|⟨w,hw,one|two⟩
  · obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) (a::(v++[a]))
      (five_image M a e c entry v bad) u (by omega)
    simp only [List.length_cons,List.length_append,List.length_nil] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩


end FifteenEarly


end LongReturns

open LongReturns Finset in
theorem rankSixLong : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro α Q inst dec M hs reach a rank hn top safe
  classical
  have bounds : Fintype.card Q=15 ∨ Fintype.card Q=16 ∨ Fintype.card Q=17 ∨ Fintype.card Q=18 ∨
      Fintype.card Q=19 ∨ Fintype.card Q=20 ∨ Fintype.card Q=21 := by omega
  rcases bounds with n|n|n|n|n|n|n
  · let S := univ.image (fun q => M.step q a)
    let ix : S ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
    let e (i : Fin 6) : Q := (ix.symm i).val
    let c (q : Q) : Fin 6 := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
    have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
    have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
    have onto : Function.Surjective c := by
      intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
      exact ⟨q,ei ((entry q).symm.trans eq)⟩
    have four (v : List α) (vl : v.length≤4) : Function.Injective (PoolBalls.row M e c v) := by
      by_contra bad
      have hit := RankSixTwentyTwo.five_image M a e c entry v bad
      have low := safe (a::(v++[a])) (by norm_num [n];omega)
      omega
    rw [n]
    by_cases five : ∀ v : List α,v.length≤5 → Function.Injective (PoolBalls.row M e c v)
    · exact LateSix.fifteen M hs a rank n reach e c ei onto entry five
    push Not at five
    obtain ⟨v,vl,bad⟩ := five
    exact FifteenEarly.five M hs n reach a e c ei onto entry four v vl bad
  · rw [n]
    exact SixWindow.sixteen M hs a rank n reach (by simpa [n] using safe)
  · rcases LongSeventeen.strong_exact M hs a rank n reach with ⟨w,hw,b⟩|⟨v,vl,h⟩
    · exact ⟨w,hw,by rw [n];exact b⟩
    · have x := safe v (by simpa [n] using vl)
      omega
  · rcases LongEighteen.strong_exact M hs a rank n reach with ⟨w,hw,b⟩|⟨v,vl,h⟩
    · exact ⟨w,hw,by rw [n];exact b.trans (by decide)⟩
    · have x := safe v (by simpa [n] using vl)
      omega
  · exact SixWindow.late M hs a rank reach 19 5 7 n (by decide) (by decide) (by decide) (by decide)
      (by simpa [n] using safe) (by decide)
  · exact SixWindow.late M hs a rank reach 20 5 8 n (by decide) (by decide) (by decide) (by decide)
      (by simpa [n] using safe) (by decide)
  · exact SixWindow.late M hs a rank reach 21 6 8 n (by decide) (by decide) (by decide) (by decide)
      (by simpa [n] using safe) (by decide)


/-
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

theorem rankFiveShort : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro α Q inst dec M hs ge b r6 t rank L branch
  rcases branch with fast|⟨reach,k,room,graph,cycle⟩
  · obtain ⟨w,hw,cost⟩ := FiveWindow.SixPrice.reset M hs ge b r6 t rank
    exact ⟨w,hw,by omega⟩
  · exact FiveWindow.Pentagon.bound M hs (by omega) reach ge b r6 t rank k room L graph cycle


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


namespace RankSixFromFifteen
open Finset CernyTerminalSplice SixReturnMotion PoolBalls AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

/-- Terminal components that retain all six images cost at most 195
when they have at most fourteen states. The initial letter is paid outside. -/
theorem smallSix (cheap : H4) (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q≤14) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤195 := by
  classical
  have ge : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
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
  swap
  · push Not at four
    obtain ⟨v,vl,bad⟩ := four
    have hit := RankSixTwentyTwo.five_image M a e c entry v bad
    exact cheap M hs ge [a] rank.le _ hit 195
      (Or.inr ⟨reach,4,by omega,by simp;omega,by simp;omega⟩)
  obtain ⟨p,pl,loss⟩ := short_fiber_collision M hs c onto e (by decide)
  have len : p.length≤9 := by simp [I] at pl;omega
  have tail : (Fintype.card Q).choose 2-(3*Fintype.card Q-36)+1≤86 := by
    interval_cases h : Fintype.card Q <;> decide
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ
  · have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 3 4 (by decide) (by omega) four
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry _ rfl ge 3 4 (by decide) chain full p loss
    exact ⟨w,hw,by omega⟩
  have eq : Fintype.card Q=14 := by
    by_contra ne
    exact full (full_orbit M reach a e c ei entry 4 (by omega) four)
  by_cases five : ∀ v : List α,v.length≤5 → Function.Injective (row M e c v)
  · have chain := TwoPoolInheritance.inherit M reach e c ei onto 1 4 5 (by decide) (by decide) (by omega) five full
    have f5 := full_orbit M reach a e c ei entry 5 (by omega) five
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry _ rfl ge 1 5 (by decide) chain f5 p loss
    exact ⟨w,hw,by omega⟩
  push Not at five
  obtain ⟨v,vl,bad⟩ := five
  have cut : BoundaryOutput.Result M 1 6 2 6 10 := by
    have z := SparseGate.boundary M reach e c ei onto [a] entry 1 4 4 (by decide) (by decide)
      (by simp [I,eq]) (by simp [I,eq]) (by simp [I,eq]) four full v vl bad
    simpa [I,eq] using z
  rcases cut with ⟨z,zr,zl⟩|⟨w,hw,one|two⟩
  · have hit := RankSixTwentyTwo.five_image M a e c entry v bad
    obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) _ hit z (by omega)
    simp [eq] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

theorem strong (long : H3) (cheap : H4) (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : 15≤Fintype.card Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases top : Fintype.card Q≤21
  · exact fromFifteen long cheap M hs reach a rank n top
  obtain ⟨t,hr,hl⟩ := five_of_six M hs (by omega) a (by omega)
  obtain ⟨w,hw,b⟩ := five_word_cost M hs (by omega) t hr
  refine ⟨w,hw,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 22≤Fintype.card Q by omega)
  rw [hj] at hl b ⊢
  rw [show 22+j-1=j+21 by omega,show (j+21)^2=j*j+42*j+441 by ring]
  omega

theorem assemble (long : H3) (cheap : H4) (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 15≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  have easy : 11*Fintype.card Q+1≤(Fintype.card Q-1)^2 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le n
    rw [hj,show 15+j-1=j+14 by omega,show (j+14)^2=j*j+28*j+196 by ring]
    omega
  have square : 196≤(Fintype.card Q-1)^2 := Nat.pow_le_pow_left (show 14≤Fintype.card Q-1 by omega) 2
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases six : (univ.image (fun q => M.step q a)).card=6
    · exact strong long cheap M hs a six n connected
    obtain ⟨w,hw,b⟩ := five_word_cost M hs (by omega) [a] (by change (univ.image (fun q => M.step q a)).card≤5;omega)
    simp only [List.length_singleton] at b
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
  let F := univ.image (fun q => M.step q a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤6 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases six : U.card=6
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by change F.card≤_;rw [count,six];exact rank)
    have enter (q : Q) : M.step q a∈D := by
      have mem : M.step q a∈F := mem_image_of_mem _ (mem_univ q)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length+1≤(Fintype.card Q-1)^2 := by
      by_cases large : 15≤Fintype.card D
      · obtain ⟨w,hw,b⟩ := strong long cheap R syncD a six large reachD
        have strict : (Fintype.card D-1)^2<(Fintype.card Q-1)^2 :=
          Nat.pow_lt_pow_left (by omega) (by decide)
        exact ⟨w,hw,by omega⟩
      obtain ⟨w,hw,b⟩ := smallSix cheap R syncD a six (by omega) reachD
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun q => ?_⟩,by simpa using b⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step q a,enter q⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧ 1+6*(Fintype.card Q-D.card)+w.length≤(Fintype.card Q-1)^2 := by
    by_cases ge : 5≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := five_word_cost R syncD ge [a] (by change U.card≤5;omega)
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤16 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤4 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 6 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

end RankSixFromFifteen


end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1

/- All lengths are measured on the original alphabet. No assumption on
connectivity, the other letters, or short words occurs in this theorem. -/
namespace RankSixFromFifteen
open Finset
theorem square {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 15≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.RankSixFromFifteen.assemble rankSixLong rankFiveShort M hs a rank n

theorem residual : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 :=
  fun lo mid => OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.main lo mid rankSixLong rankFiveShort

#print axioms square
#print axioms residual
end RankSixFromFifteen
