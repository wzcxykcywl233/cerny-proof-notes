import RankSixBalance

/-! Short physical excursions detect invariance on every actual return image.
The proof on function columns uses the codimension of the physical image. -/
namespace ReturnInvariant
open Finset
theorem extend {α Q R : Type*} [Fintype Q] [Fintype R] (M : DFA α Q)
    (e : R→Q) (ein : Function.Injective e) (f : Q→R) (onto : Function.Surjective f)
    (U : Submodule ℚ (R→ℚ))
    (short : ∀ w : List α,w.length≤Fintype.card Q-Fintype.card R+1 →
      ∀ g∈U,(fun i => g (f (M.evalFrom (e i) w)))∈U) :
    ∀ w : List α, ∀ g∈U,(fun i => g (f (M.evalFrom (e i) w)))∈U := by
  classical
  let res := LinearMap.funLeft ℚ ℚ e
  let test := U.mkQ.comp res
  let H := test.ker
  have memH (x : Q→ℚ) : x∈H ↔ (fun i => x (e i))∈U := by
    change U.mkQ (fun i => x (e i))=0 ↔ _
    exact Submodule.Quotient.mk_eq_zero U
  have surj : Function.Surjective test := U.mkQ_surjective.comp (LinearMap.funLeft_surjective_of_injective ℚ ℚ e ein)
  have cnt := test.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi] at cnt
  have cnt' := U.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at cnt'
  let lift := (LinearMap.funLeft ℚ ℚ f).comp U.subtype
  let orbit (w : List α) (g : U) : Q→ℚ := fun q => g.val (f (M.evalFrom q w))
  let V (k : ℕ) : Submodule ℚ (Q→ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : U),w.length≤k ∧ x=orbit w g}
  have gen (w : List α) (g : U) {k} (hl : w.length≤k) : orbit w g∈V k :=
    Submodule.subset_span ⟨w,g,hl,rfl⟩
  have mono {j k : ℕ} (h : j≤k) : V j≤V k := by
    apply Submodule.span_mono
    rintro _ ⟨w,g,wl,rfl⟩
    exact ⟨w,g,wl.trans h,rfl⟩
  have li : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f onto).comp Subtype.val_injective
  have first : LinearMap.range lift≤V 0 := by
    rintro _ ⟨g,rfl⟩
    exact gen [] g le_rfl
  have base := Submodule.finrank_mono first
  rw [LinearMap.finrank_range_of_inj li] at base
  let d := Fintype.card Q-Fintype.card R+1
  have safe : V d≤H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,g,wl,rfl⟩
    exact (memH _).mpr (short w wl g.val g.property)
  have dims : Fintype.card R≤Fintype.card Q := Fintype.card_le_of_injective _ ein
  obtain ⟨j,jd,same⟩ : ∃ j<d,V j=V (j+1) := by
    by_contra! h
    have count (i : ℕ) (il : i≤d) : Module.finrank ℚ U+i≤Module.finrank ℚ (V i) := by
      induction i with
      | zero => simpa using base
      | succ i ih =>
        have prev := ih (by omega)
        change Module.finrank ℚ U+(i+1)≤Module.finrank ℚ (V (i+1))
        have now : Module.finrank ℚ (V i)<Module.finrank ℚ (V (i+1)) := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono (Nat.le_succ i)) (h i (by omega)))
        omega
    have low := count d le_rfl
    have high := Submodule.finrank_mono safe
    change Module.finrank ℚ (V d)≤Module.finrank ℚ test.ker at high
    have lengthD : d=Fintype.card Q-Fintype.card R+1 := rfl
    omega
  let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
  have step (a : α) (x : Q→ℚ) (hx : x∈V j) : T a x∈V j := by
    have incl : (V j).map (T a)≤V (j+1) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨w,g,wl,rfl⟩
      exact gen (a::w) g (by simp;omega)
    rw [←same] at incl
    exact incl ⟨x,hx,rfl⟩
  have all (w : List α) (g : U) : orbit w g∈V j := by
    induction w with
    | nil => exact gen [] g (by simp)
    | cons a w ih => exact step a _ ih
  intro w g hg
  exact (memH _).mp (safe (mono (Nat.le_of_lt jd) (all w ⟨g,hg⟩)))
#print axioms extend
end ReturnInvariant
