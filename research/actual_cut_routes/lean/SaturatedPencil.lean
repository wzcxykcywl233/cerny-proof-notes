import SaturatedRows

/-! On a common codimension-one hyperplane, the physical image of every
row is determined up to a scalar by one genuine within-fibre difference. -/
namespace SaturatedPencil
open Submodule Module Finset SaturatedRows
variable {Q I α : Type*}

theorem factor (c f : Q → I) (onto : Function.Surjective c) (same : ∀ q x,c q=c x → f q=f x) :
    (push c).ker≤(push f).ker := by
  classical
  let h : I → I := fun i => f (Function.surjInv onto i)
  have eq : f=h ∘ c := funext (fun q => same q _ (Function.rightInverse_surjInv onto (c q)).symm)
  rw [eq]
  change (push c).ker≤(Finsupp.lmapDomain ℚ ℚ (h ∘ c)).ker
  rw [Finsupp.lmapDomain_comp]
  intro x hx;rw [LinearMap.mem_ker,LinearMap.comp_apply,show Finsupp.lmapDomain ℚ ℚ c x=0 from hx,map_zero]

theorem conflict (c f : Q → I) (onto : Function.Surjective c) (nz : ¬(push c).ker≤(push f).ker) :
    ∃ q x : Q,c q=c x ∧ f q≠f x := by
  by_contra! same;exact nz (factor c f onto same)

theorem pair_mem (c : Q → I) {x y : Q} (same : c x=c y) : atom x-atom y∈(push c).ker := by
  rw [LinearMap.mem_ker,map_sub,push_atom,push_atom,same,sub_self]

theorem different {x y : I} (ne : x≠y) : atom x-atom y≠0 := by
  intro bad
  have read:=congrArg (fun v : Row I => v x) bad
  simpa [atom,Finsupp.single_apply,ne,ne.symm] using read

theorem proportional [Fintype Q] (K H : Submodule ℚ (Row Q)) (F : Row Q →ₗ[ℚ] Row I)
    (small : K ⊓ F.ker=H) (gap : finrank ℚ H+1=finrank ℚ K)
    (x : Row Q) (hx : x∈K) (nx : F x≠0) (y : Row Q) (hy : y∈K) :
    ∃ a : ℚ,F y=a • F x := by
  let W:=H ⊔ Submodule.span ℚ {x}
  have xw : x∈W := (show Submodule.span ℚ {x}≤W from le_sup_right) (Submodule.subset_span (by simp))
  have inside : W≤K := sup_le (small ▸ inf_le_left) (Submodule.span_le.mpr (by simpa using hx))
  have jump : H<W := lt_of_le_not_ge le_sup_left (by intro rev;exact nx (show F x=0 from (show x∈K ⊓ F.ker from small ▸ rev xw).2))
  have up:=Submodule.finrank_lt_finrank_of_lt jump
  have eq : W=K := Submodule.eq_of_le_of_finrank_le inside (by omega)
  obtain ⟨a,ha,b,hb,ab⟩:=Submodule.mem_sup.mp (show y∈W from eq ▸ hy)
  obtain ⟨t,te⟩:=Submodule.mem_span_singleton.mp hb
  have zero : F a=0 := (show a∈K ⊓ F.ker from small ▸ ha).2
  refine ⟨t,?_⟩;rw [←ab,map_add,zero,zero_add,←te,map_smul]

theorem support_pair (a b i j : I) (ne : a≠b) (t : ℚ) (eq : atom a-atom b=t • (atom i-atom j)) :
    (a=i ∨ a=j) ∧ (b=i ∨ b=j) := by
  classical
  constructor
  · by_contra! bad
    have read:=congrArg (fun v : Row I => v a) eq
    simp [atom,Finsupp.single_apply,bad.1.symm,bad.2.symm,ne.symm] at read
  · by_contra! bad
    have read:=congrArg (fun v : Row I => v b) eq
    simp [atom,Finsupp.single_apply,bad.1.symm,bad.2.symm,ne] at read

theorem paired [Fintype Q] (c f : Q → I) (onto : Function.Surjective c)
    (H : Submodule ℚ (Row Q)) (common : (push c).ker ⊓ (push f).ker=H)
    (gap : finrank ℚ H+1=finrank ℚ (push c).ker) (nz : ¬(push c).ker≤(push f).ker) :
    ∃ i j : I,i≠j ∧ (∀ x∈(push c).ker,∃ t : ℚ,push f x=t • (atom i-atom j)) ∧
      ∀ x y : Q,c x=c y → f x≠f y → (f x=i ∨ f x=j) ∧ (f y=i ∨ f y=j) := by
  obtain ⟨a,b,ab,dist⟩:=conflict c f onto nz
  let x:=atom a-atom b
  have xk : x∈(push c).ker := pair_mem c ab
  have val : push f x=atom (f a)-atom (f b) := by simp only [x,map_sub,push_atom]
  have xp : push f x≠0 := val ▸ different dist
  have all (y : Row Q) (hy : y∈(push c).ker) : ∃ t : ℚ,push f y=t • (atom (f a)-atom (f b)) := by
    rw [←val];exact proportional _ H (push f) common gap x xk xp y hy
  refine ⟨f a,f b,dist,all,?_⟩
  intro q z eq ne;obtain ⟨t,op⟩:=all _ (pair_mem c eq)
  rw [map_sub,push_atom,push_atom] at op
  exact support_pair _ _ _ _ ne t op

#print axioms paired
end SaturatedPencil
