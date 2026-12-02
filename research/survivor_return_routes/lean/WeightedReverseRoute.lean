import ForwardSurvivorBudget
import Mathlib.Tactic

/-! A route charged to the different target masses that actually exist.
Target cardinality is allowed to drop in a paid step. -/
namespace WeightedReverseRoute
open Finset
variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

def wt (weight : Q → ℕ) (S : Finset Q) : ℕ := ∑ x ∈ S, weight x
def pre (D : Finset Q) (w : List α) (T : Finset Q) : Finset Q :=
  D.filter (fun x => M.evalFrom x w ∈ T)
def closed (D : Finset Q) (w : List α) : Prop := ∀ x ∈ D, M.evalFrom x w ∈ D

omit [DecidableEq Q] in
theorem closed_append {D : Finset Q} {v w : List α} (a : closed M D v) (b : closed M D w) :
    closed M D (v++w) := by
  intro x hx
  rw [DFA.evalFrom_of_append]
  exact b _ (a x hx)

theorem pre_append {D : Finset Q} {v w : List α} (h : closed M D v) (T : Finset Q) :
    pre M D (v++w) T = pre M D v (pre M D w T) := by
  ext x
  simp only [pre,mem_filter,DFA.evalFrom_of_append]
  exact ⟨fun a => ⟨a.1,h x a.1,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩

omit [DecidableEq Q] in
theorem wt_mono (weight : Q → ℕ) {S T : Finset Q} (sub : S ⊆ T) :
    wt weight S ≤ wt weight T :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem wt_strict (weight : Q → ℕ) (pos : ∀ x, 0 < weight x)
    {S T : Finset Q} (sub : S ⊆ T) (ne : S ≠ T) : wt weight S < wt weight T := by
  classical
  obtain ⟨x,hT,hS⟩ : ∃ x ∈ T, x ∉ S := by
    by_contra! h
    exact ne (Subset.antisymm sub h)
  have one : insert x S ⊆ T := insert_subset hT sub
  have le := wt_mono weight one
  simp only [wt,sum_insert hS] at le ⊢
  have := pos x
  omega

def levels (D : Finset Q) (weight : Q → ℕ) : Finset ℕ := D.powerset.image (wt weight)
def remaining (D : Finset Q) (weight : Q → ℕ) (S : Finset Q) : Finset ℕ :=
  (levels D weight).filter (fun k => wt weight S ≤ k ∧ k < wt weight D)

omit [DecidableEq Q] in
theorem fewer {D S T : Finset Q} (weight : Q → ℕ) (sub : S ⊆ D)
    (small : wt weight S < wt weight D) (gain : wt weight S < wt weight T) :
    (remaining D weight T).card < (remaining D weight S).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    obtain ⟨kl,lo,hi⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨kl,gain.le.trans lo,hi⟩
  · intro eq
    have hs : wt weight S ∈ remaining D weight S := mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_powerset.mpr sub),le_rfl,small⟩
    rw [←eq] at hs
    exact (Nat.not_le_of_lt gain) (mem_filter.mp hs).2.1

theorem to_target (D : Finset Q) (weight : Q → ℕ) (pos : ∀ x, 0 < weight x) (B : ℕ)
    (step : ∀ S : Finset Q, S ⊆ D → S.Nonempty → S ≠ D →
      ∃ w : List α, w.length ≤ B ∧ wt weight S < wt weight (pre M D w S))
    (S : Finset Q) (sub : S ⊆ D) (non : S.Nonempty) :
    ∃ w : List α, w.length ≤ (remaining D weight S).card*B ∧
      ∀ x ∈ D, M.evalFrom x w ∈ S := by
  classical
  generalize hnum : (remaining D weight S).card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases all : S=D
    · subst S
      exact ⟨[],Nat.zero_le _,fun x hx => hx⟩
    obtain ⟨b,cost,gain⟩ := step S sub non all
    let T := pre M D b S
    have nn : T.Nonempty := by
      by_contra! empty
      have zero : T=∅ := empty
      change wt weight S < wt weight T at gain
      simp [zero,wt] at gain
    have lt := fewer weight sub (wt_strict weight pos sub all) gain
    change (remaining D weight T).card < _ at lt
    rw [hnum] at lt
    obtain ⟨v,vl,hit⟩ := ih _ lt T (filter_subset _ _) nn rfl
    refine ⟨v++b,?_,?_⟩
    · rw [List.length_append]
      have bound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at bound
      omega
    · intro x hx
      rw [DFA.evalFrom_of_append]
      exact (mem_filter.mp (hit x hx)).2

theorem reset (D : Finset Q) (weight : Q → ℕ) (pos : ∀ x, 0 < weight x) (B : ℕ)
    (step : ∀ S : Finset Q, S ⊆ D → S.Nonempty → S ≠ D →
      ∃ w : List α, w.length ≤ B ∧ wt weight S < wt weight (pre M D w S))
    (u : List α) (entry : ∀ x, M.evalFrom x u ∈ D) (q : Q) (hq : q ∈ D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ u.length+(remaining D weight {q}).card*B := by
  obtain ⟨w,wl,hit⟩ := to_target M D weight pos B step {q}
    (singleton_subset_iff.mpr hq) (singleton_nonempty _)
  refine ⟨u++w,⟨q,?_⟩,by simpa only [List.length_append] using Nat.add_le_add_left wl u.length⟩
  intro x
  rw [DFA.evalFrom_of_append]
  exact mem_singleton.mp (hit _ (entry x))

#print axioms reset
end WeightedReverseRoute
