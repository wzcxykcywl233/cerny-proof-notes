import MoorePhysical

/-! Growth of the physical suffix flag before the first failure, from
either the mass witness or the separation of two old representatives. -/
namespace MooreFlag
open MooreUnit MoorePhysical SaturatedRows Module
variable {Q I B α : Type*}

private theorem split_end {w : List α} {j D : ℕ} (len : w.length=D) (early : j+1<D) :
    ∃ u v, u++v=w ∧ u.length+j<D ∧ v.length=j+1 := by
  let k := D-(j+1)
  refine ⟨w.take k,w.drop k,List.take_append_drop _ _,?_,?_⟩
  · simp [List.length_take,len,k]; omega
  · simp [List.length_drop,len,k]; omega

theorem from_mass [Fintype I] (M : DFA α Q) (e : I → Q) (c : Q → B)
    {D : ℕ} {w : List α} (len : w.length=D)
    (short : ∀ u : List α, u.length<D → tally (ret M e c u)=tally (c ∘ e))
    (fail : tally (ret M e c w) ≠ tally (c ∘ e))
    (j : ℕ) (early : j+1<D) : hidden M c (j+1) < hidden M c j := by
  obtain ⟨u,v,uv,small,vl⟩ := split_end len early
  apply lt_of_le_not_ge (hidden_anti M c (Nat.le_succ j))
  intro no
  have witness := prefix_hidden M e c D j short small
  have zero := no witness v (by omega)
  rw [after_prefix,uv,short v (by omega),sub_eq_zero] at zero
  exact fail zero

theorem from_separation (M : DFA α Q) (c : Q → B)
    {D : ℕ} {w : List α} {x y : Q} (len : w.length=D)
    (short : ∀ u : List α, u.length<D → c (M.evalFrom x u)=c (M.evalFrom y u))
    (fail : c (M.evalFrom x w) ≠ c (M.evalFrom y w))
    (j : ℕ) (early : j+1<D) : hidden M c (j+1) < hidden M c j := by
  obtain ⟨u,v,uv,small,vl⟩ := split_end len early
  have before : Same M c j (M.evalFrom x u) (M.evalFrom y u) := by
    intro t tl
    simpa [DFA.evalFrom_of_append] using short (u++t) (by simp;omega)
  apply lt_of_le_not_ge (hidden_anti M c (Nat.le_succ j))
  intro no
  have lift := (pair_hidden M c (j+1) _ _).mp (no ((pair_hidden M c j _ _).mpr before))
  have merge := lift v (by omega)
  apply fail
  simpa [←uv,DFA.evalFrom_of_append] using merge

/-- The rank cap is the number of independent suffix tests available up to
h+1. The resulting unit drop is precisely that used by physical_or_stable. -/
theorem pick [Fintype Q] (M : DFA α Q) (c : Q → B) (h : ℕ)
    (strict : ∀ i ≤ h, hidden M c (i+1) < hidden M c i)
    (cap : finrank ℚ (hidden M c 0) - finrank ℚ (hidden M c (h+1)) ≤ 2*h+1) :
    ∃ i ≤ h, finrank ℚ (hidden M c (i+1))+1 = finrank ℚ (hidden M c i) ∧
      finrank ℚ (hidden M c 0)-finrank ℚ (hidden M c i) ≤ 2*h := by
  let q := fun i => finrank ℚ (hidden M c 0)-finrank ℚ (hidden M c i)
  have top (i : ℕ) : finrank ℚ (hidden M c i) ≤ finrank ℚ (hidden M c 0) :=
    Submodule.finrank_mono (hidden_anti M c (Nat.zero_le i))
  have grow (i : ℕ) (hi : i ≤ h) : q i < q (i+1) := by
    have a := Submodule.finrank_lt_finrank_of_lt (strict i hi)
    have b := top i
    dsimp [q]; omega
  obtain ⟨i,hi,jump,afford⟩ := first_unit q h grow cap
  refine ⟨i,hi,?_,afford⟩
  have a := top i
  have b := top (i+1)
  dsimp [q] at jump; omega

#print axioms from_mass
#print axioms from_separation
#print axioms pick
end MooreFlag
