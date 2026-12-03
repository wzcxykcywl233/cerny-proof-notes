import SaturatedRows

/-! Moore refinement for the actual suffix outputs of a physical DFA. -/
namespace MooreUnit
open SaturatedRows Module
variable {Q α B : Type*}

/-- These are the physical colours observed after real input words. -/
def Same (M : DFA α Q) (c : Q → B) (j : ℕ) (x y : Q) : Prop :=
  ∀ w : List α, w.length ≤ j → c (M.evalFrom x w) = c (M.evalFrom y w)

noncomputable abbrev see (M : DFA α Q) (c : Q → B) (w : List α) : Row Q →ₗ[ℚ] Row B :=
  push (fun q => c (M.evalFrom q w))

noncomputable def hidden (M : DFA α Q) (c : Q → B) (j : ℕ) : Submodule ℚ (Row Q) where
  carrier := {z | ∀ w : List α, w.length ≤ j → see M c w z = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy w hw
    rw [map_add,hx w hw,hy w hw,add_zero]
  smul_mem' := by
    intro k x hx w hw
    rw [map_smul,hx w hw,smul_zero]

theorem hidden_anti (M : DFA α Q) (c : Q → B) {i j : ℕ} (h : i ≤ j) :
    hidden M c j ≤ hidden M c i := fun _ hx w hw => hx w (hw.trans h)

private theorem atom_injective : Function.Injective (atom : B → Row B) := by
  classical
  intro x y eq
  by_contra different
  have e := congrArg (fun v : Row B => v x) eq
  simp [atom,different] at e

theorem pair_hidden (M : DFA α Q) (c : Q → B) (j : ℕ) (x y : Q) :
    atom x - atom y ∈ hidden M c j ↔ Same M c j x y := by
  constructor
  · intro h w len
    have zero := h w len
    rw [map_sub,push_atom,push_atom,sub_eq_zero] at zero
    exact atom_injective zero
  · intro h w len
    rw [map_sub,push_atom,push_atom,h w len,sub_self]

/-- Equality of two neighbouring physical partitions already makes the old
partition invariant under every input, including arbitrarily long words. -/
theorem stable (M : DFA α Q) (c : Q → B) (j : ℕ)
    (keep : ∀ x y, Same M c j x y → Same M c (j+1) x y)
    {x y} (eq : Same M c j x y) (v : List α) :
    Same M c j (M.evalFrom x v) (M.evalFrom y v) := by
  induction v generalizing x y with
  | nil => exact eq
  | cons a v ih =>
    apply ih
    intro w hw
    exact keep x y eq (a::w) (by simp; omega)

private theorem span_mod {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {U K : Submodule ℚ V} (incl : U ≤ K)
    (one : finrank ℚ U + 1 = finrank ℚ K) {v : V} (vk : v ∈ K) (vu : v ∉ U)
    {z : V} (zk : z ∈ K) : ∃ (a : ℚ), z - a • v ∈ U := by
  classical
  let L := U ⊔ Submodule.span ℚ {v}
  have uL : U ≤ L := le_sup_left
  have vL : v ∈ L := (show Submodule.span ℚ {v} ≤ L from le_sup_right) (Submodule.mem_span_singleton_self v)
  have proper : U < L := lt_of_le_not_ge uL fun back => vu (back vL)
  have low := Submodule.finrank_lt_finrank_of_lt proper
  have lK : L ≤ K := sup_le incl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr vk))
  have eq : L = K := Submodule.eq_of_le_of_finrank_le lK (by omega)
  have hz : z ∈ L := eq.symm ▸ zk
  obtain ⟨u,hu,s,hs,us⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨a,by rw [←us]; simpa using hu⟩

/-- The dimension hypothesis is the actual one-step drop in the suffix
observation kernel. All observed prefixes invisible through level j use
one real ordered pair and one scalar across every suffix coordinate. -/
theorem physical_or_stable [Fintype Q] (M : DFA α Q) (c : Q → B) (j : ℕ)
    (one : finrank ℚ (hidden M c (j+1)) + 1 = finrank ℚ (hidden M c j)) :
    (∃ x y : Q, Same M c j x y ∧ ¬ Same M c (j+1) x y ∧
      ∀ z ∈ hidden M c j, ∃ a : ℚ, ∀ w : List α, w.length ≤ j+1 →
        see M c w z = a • (atom (c (M.evalFrom x w)) - atom (c (M.evalFrom y w)))) ∨
    (∀ x y : Q, Same M c j x y → ∀ w : List α,
      Same M c j (M.evalFrom x w) (M.evalFrom y w)) := by
  classical
  by_cases closed : ∀ x y, Same M c j x y → Same M c (j+1) x y
  · exact Or.inr fun x y eq w => stable M c j closed eq w
  · push Not at closed
    obtain ⟨x,y,old,fresh⟩ := closed
    have vK := (pair_hidden M c j x y).mpr old
    have vU := mt (pair_hidden M c (j+1) x y).mp fresh
    refine Or.inl ⟨x,y,old,fresh,?_⟩
    intro z hz
    obtain ⟨a,ha⟩ := span_mod (hidden_anti M c (Nat.le_succ j)) one vK vU hz
    refine ⟨a,?_⟩
    intro w len
    have zero := ha w len
    rw [map_sub,map_smul,map_sub,push_atom,push_atom,sub_eq_zero] at zero
    exact zero

/-- Counting in a flag with a fixed amount of spare dimension. -/
theorem first_unit (q : ℕ → ℕ) (h : ℕ)
    (grow : ∀ i ≤ h, q i < q (i+1)) (cap : q (h+1) ≤ 2*h+1) :
    ∃ i ≤ h, q (i+1) = q i + 1 ∧ q i ≤ 2*h := by
  have mono : ∀ y ≤ h+1, ∀ x ≤ y, q x ≤ q y := by
    intro y
    induction y with
    | zero =>
      intro _ x hx
      have : x = 0 := by omega
      simp [this]
    | succ y ih =>
      intro hy x hx
      by_cases eq : x=y+1
      · simp [eq]
      · exact (ih (by omega) x (by omega)).trans (grow y (by omega)).le
  by_contra! bad
  have jump (i : ℕ) (hi : i ≤ h) : q i+2 ≤ q (i+1) := by
    have g := grow i hi
    have b := bad i hi
    have m := mono (h+1) (by omega) (i+1) (by omega)
    omega
  have lower : ∀ y ≤ h+1, 2*y ≤ q y := by
    intro y
    induction y with
    | zero => omega
    | succ y ih =>
      intro hy
      have l := ih (by omega)
      have n := jump y (by omega)
      omega
  have l := lower (h+1) (by omega)
  omega

#print axioms first_unit
#print axioms physical_or_stable
#print axioms stable
end MooreUnit
