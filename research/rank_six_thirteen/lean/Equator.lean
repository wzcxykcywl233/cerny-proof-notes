import EqualCore
/-! The balanced cut of the maximum independent sets supplies an affine constraint
at the exact half-rank threshold. -/
namespace LongReturns.LowWord
open Finset ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 900000 in
theorem half (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α) (k : ℕ) (lo : 2≤k)
    (rank : (univ.image (fun q => M.evalFrom q b)).card=2*k) (B : ℕ)
    (next : PairIn M (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-1)) := by
  classical
  let S := univ.image (fun q => M.evalFrom q b)
  let ix : S ≃ Fin (2*k) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : Fin (2*k)) : Q := (ix.symm i).val
  let c (q : Q) : Fin (2*k) := ix ⟨M.evalFrom q b,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q b=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  let R (x y : Fin (2*k)) := Cheap M B (e x) (e y)
  have cap (X : Finset (Fin (2*k))) (ind : CommonCore.Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    let iy : Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,ne,ed⟩ := next (fun i => e (iy.symm i).val)
      (fun _ _ eq => iy.symm.injective (Subtype.ext (ei eq)))
    exact ind _ (sub (iy.symm i).property) _ (sub (iy.symm j).property)
      (fun h => ne (iy.symm.injective (Subtype.ext h))) ed
  obtain ⟨D,j,pos,lt,all⟩ := CommonCore.balanced R k lo (Fintype.card_fin _) cap
  let f (q : Q) : ℚ := (if c q∈D then (k:ℚ) else 0)-j
  have nz (q : Q) : f q≠0 := by
    have jp : 0<(j:ℚ) := by exact_mod_cast pos
    have js : (j:ℚ)<k := by exact_mod_cast lt
    unfold f
    split <;> linarith
  intro t _
  obtain ⟨w,wl,bad⟩ := CommonCore.breakCount k (by omega) M hs f t nz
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
  have independent : CommonCore.Independent R (univ.image g) := by
    intro i hi j hj ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact hard x y (fun h => ne (congrArg g h))
  let U := univ.filter (fun i : Fin k => g i∈D)
  have eq : U.image g=univ.image g∩D := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp hi).2⟩
    intro h
    obtain ⟨hx,hd⟩ := mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have card : U.card=j := by
    rw [←card_image_of_injective U inj,eq]
    exact all _ (by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]) independent
  apply bad
  change (∑ i : Fin k,((if g i∈D then (k:ℚ) else 0)-j))=0
  rw [sum_sub_distrib,←sum_filter]
  change (∑ _i∈U,(k:ℚ)) - (∑ _i : Fin k,(j:ℚ))=0
  simp [card,mul_comm]
#print axioms half
end LongReturns.LowWord
