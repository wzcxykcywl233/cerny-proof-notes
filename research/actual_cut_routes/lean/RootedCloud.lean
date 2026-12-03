import GroupedProbeCount
namespace RootedCloud
open Finset Module SaturatedRows GroupedProbeCount
open scoped Classical
universe v
variable {W B : Type*} [Fintype B]
theorem count (d : ℕ) (V : Type v) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (bound : finrank ℚ V ≤ d) (f : W → V →ₗ[ℚ] Row B) (sep : separates f)
    (perm : W → Equiv.Perm B) (S : Finset V) (nonzero : ∀x∈S,x≠0) (each : ∀x∈S,rooted f perm x) :
    S.card ≤ 2*(2^(finrank ℚ V)-1) :=by
  classical
  by_cases empty : S=∅
  · simp [empty]
  obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  have some : ∃w,f w a≠0:=by
    by_contra! silent;exact nonzero a ha (sep _ _ (fun w => (silent w).trans (map_zero _).symm))
  obtain ⟨w,hit⟩:=some
  let F:=f w
  let k:=finrank ℚ F.range
  let l:=finrank ℚ F.ker
  have pos : 0<k:=Submodule.one_le_finrank_iff.mpr (fun zero => hit (by
    have inRange : F a∈F.range:=⟨a,rfl⟩;rwa [zero,Submodule.mem_bot] at inRange))
  have rank : k+l=finrank ℚ V:=F.finrank_range_add_finrank_ker
  let Z:=S.preimage (Subtype.val : F.ker → V) Subtype.val_injective.injOn
  let g (u : W):=(f u).comp F.ker.subtype
  have sep' : separates g:=fun x y h => Subtype.ext (sep _ _ h)
  have low : Z.card ≤ 2*(2^l-1):=count l _ le_rfl g sep' perm Z
    (fun x hx h => nonzero _ (mem_preimage.mp hx) (congrArg Subtype.val h))
    (fun _ hx => each _ (mem_preimage.mp hx))
  have zCount : Z.card=(S.filter fun x => F x=0).card:=by
    dsimp only [Z];rw [Finset.card_preimage];congr 1;ext x;simp
  let R:=(S.image F).erase 0
  have choices : R.card ≤ 2*(2^k-1):=rangeRoots F S (by
    intro x hx;obtain ⟨b,out,r⟩:=each x hx;exact ⟨out w,perm w b,r w⟩)
  let fiber (y : Row B):=(S.filter fun x => F x=y).card
  have rest : (∑y∈R,fiber y) ≤ R.card*2^l:=by
    calc ∑y∈R,fiber y ≤ ∑_y∈R,2^l:=sum_le_sum (fun y hy => slice f sep perm S each w y (mem_erase.mp hy).1)
         _ = _:=by simp
  have split : S.card ≤ fiber 0+ ∑y∈R,fiber y:=by
    have map : (S : Set V).MapsTo F ((insert 0 R : Finset (Row B)) : Set (Row B)):=by
      intro x hx
      by_cases eq : F x=0
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨eq,mem_image_of_mem _ hx⟩)
    rw [card_eq_sum_card_fiberwise map,sum_insert (notMem_erase _ _)]
  have zr : fiber 0=Z.card:=zCount.symm
  rw [zr] at split
  have exp : 2^(finrank ℚ V)=2^k*2^l:=by rw [←rank,pow_add]
  have pk : 0<2^k:=pow_pos (by decide) _
  have pl : 0<2^l:=pow_pos (by decide) _
  have pq : 0<2^k*2^l:=Nat.mul_pos pk pl
  have km : (2^k-1)*2^l+2^l=2^k*2^l:=by rw [←Nat.add_one_mul,Nat.sub_add_cancel pk]
  have maxrest:=rest.trans (Nat.mul_le_mul_right _ choices)
  rw [Nat.mul_assoc] at maxrest
  rw [exp]
  omega
termination_by d
decreasing_by
  change l<d
  omega

#print axioms count
end RootedCloud
