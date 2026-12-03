import SaturatedRows

/-! Saturation of the physical return-depth bound forces the full fibre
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

#print axioms full
#print axioms common
end SaturatedLayers
