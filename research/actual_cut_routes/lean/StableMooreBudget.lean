import MooreBaseline
/-! Once the physical Moore relation is stable, every physically
unobservable direction of the quotient remains hidden forever. -/
namespace StableMooreBudget
open Finset Module SaturatedRows MooreUnit MoorePhysical CoarseReverseBudget
open scoped Classical
variable {Q I B A : Type*} [Fintype I] [Fintype Q] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (col : Q → B) (E : I → B)

theorem factorKernel (j L : ℕ) (keep : ∀ x y : Q,Same M col j x y →
    ∀w : List A,Same M col j (M.evalFrom x w) (M.evalFrom y w)) :
    (push (proj M col j)).ker ≤ hidden M col L :=by
  intro x hx w _
  let q:=proj M col j
  let f (p : Pt M col j):=color M col j ((factor M col j keep).evalFrom p w)
  have same : (fun z => col (M.evalFrom z w))=f ∘ q:=funext fun z => (read_color M col j keep z w).symm
  change push (fun z => col (M.evalFrom z w)) x=0
  rw [same,←PaidFibreKernel.pushTwice,show push q x=0 from hx,map_zero]

theorem count (all : Function.Surjective col) {D : ℕ} (w : List A) (len : w.length=D)
    (safe : ∀u : List A,u.length<D → quiet M e col E u) (bad : ¬quiet M e col E w)
    (j : ℕ) (early : j<D) (keep : ∀ x y : Q,Same M col j x y →
      ∀v : List A,Same M col j (M.evalFrom x v) (M.evalFrom y v)) :
    D + (finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j)) ≤
      (Nat.card (Pt M col j)-Fintype.card B)+j+1 :=by
  classical
  let P:=Pt M col j
  let _ : Fintype P:=Fintype.ofFinite _
  have onto : Function.Surjective (proj M col j):=Quotient.mk_surjective
  have tail (k : ℕ) (jk : j≤k) (kd : k<D) :
      finrank ℚ (hidden M col k)+(k-j)≤finrank ℚ (hidden M col j) :=by
    induction k with
    | zero =>
      have z : j=0:=by omega
      subst j;simp
    | succ k ih =>
      by_cases eq : j=k+1
      · rw [eq];simp
      · have prev:=ih (by omega) (by omega)
        have down:=Submodule.finrank_lt_finrank_of_lt (drops M e col E w len safe bad k kd)
        omega
  have last:=tail (D-1) (by omega) (by omega)
  have floor:=Submodule.finrank_mono (factorKernel M col j (D-1) keep)
  rw [ker_size _ onto] at floor
  have rank0 : finrank ℚ (hidden M col 0)=Fintype.card Q-Fintype.card B:=by rw [zeroHidden,ker_size col all]
  have pq := Fintype.card_le_of_surjective _ onto
  have bq := Fintype.card_le_of_surjective _ all
  have toB : Function.Surjective (color M col j):=by
    intro b;obtain ⟨q,rfl⟩:=all b;exact ⟨proj M col j q,rfl⟩
  have bp:=Fintype.card_le_of_surjective _ toB
  have top:=Submodule.finrank_mono (hidden_anti M col (Nat.zero_le j))
  rw [Nat.card_eq_fintype_card]
  omega

#print axioms count
end StableMooreBudget
