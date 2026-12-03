import MooreFlag
import PaidFibreKernel

/-! The whole physical within-block kernel survives up to the last
quiet suffix level. Counting reversed tests alone recovers the full N-r
slack, including the strict suffix-flag and its first unit drop. -/
namespace CoarseReverseBudget
open Finset Module SaturatedRows MooreUnit
variable {Q I B A : Type*} [Fintype I] [Fintype Q] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (col : Q → B) (E : I → B)

def quiet (w : List A) := tally (ret M e col w)=tally (col ∘ e) ∧
  ∀i k,E i=E k → ret M e col w i=ret M e col w k

theorem zeroHidden : hidden M col 0=(push col).ker := by
  ext x;constructor
  · intro h;exact h [] (by simp)
  · intro h w hw
    rw [List.length_eq_zero_iff.mp (by omega : w.length=0)]
    exact h

theorem kernelSurvives (onto : Function.Surjective E) (m : ℕ)
    (safe : ∀u : List A,u.length ≤ m → ∀i k,E i=E k → ret M e col u i=ret M e col u k)
    (x : Row I) (hx : x∈(push E).ker) : push e x∈hidden M col m := by
  intro u hu
  let f (b : B):=ret M e col u (Function.surjInv onto b)
  have same : (fun q => col (M.evalFrom q u)) ∘ e=f ∘ E:=by
    funext i
    exact safe u hu _ _ (Function.rightInverse_surjInv onto _).symm
  change push (fun q => col (M.evalFrom q u)) (push e x)=0
  rw [PaidFibreKernel.pushTwice,same,←PaidFibreKernel.pushTwice,show push E x=0 from hx,map_zero]

theorem floorRank (inj : Function.Injective e) (onto : Function.Surjective E) (m : ℕ)
    (safe : ∀u : List A,u.length ≤ m → ∀i k,E i=E k → ret M e col u i=ret M e col u k) :
    Fintype.card I-Fintype.card B ≤ finrank ℚ (hidden M col m) := by
  let f : (push E).ker →ₗ[ℚ] hidden M col m:=
    ((push e).comp (push E).ker.subtype).codRestrict _ (fun x => kernelSurvives M e col E onto m safe x x.property)
  have ei : Function.Injective (push e) := Finsupp.mapDomain_injective inj
  have fi : Function.Injective f:=by
    intro x y h
    exact Subtype.ext (ei (congrArg Subtype.val h))
  have size:=LinearMap.finrank_le_finrank_of_injective fi
  rw [ker_size E onto] at size
  exact size

theorem drops {D : ℕ} (word : List A) (len : word.length=D)
    (safe : ∀u : List A,u.length<D → quiet M e col E u) (bad : ¬quiet M e col E word)
    (j : ℕ) (early : j+1<D) : hidden M col (j+1)<hidden M col j := by
  by_cases mass : tally (ret M e col word)=tally (col ∘ e)
  · have fail : ¬(∀i k,E i=E k → ret M e col word i=ret M e col word k):=fun all => bad ⟨mass,all⟩
    push Not at fail
    obtain ⟨i,k,same,apart⟩:=fail
    exact MooreFlag.from_separation M col len (fun u hu => (safe u hu).2 i k same) apart j early
  · exact MooreFlag.from_mass M e col len (fun u hu => (safe u hu).1) mass j early

theorem flagCap (inj : Function.Injective e) (onto : Function.Surjective E) (colorOnto : Function.Surjective col)
    {D : ℕ} (pos : 0<D) (word : List A) (len : word.length=D)
    (safe : ∀u : List A,u.length<D → quiet M e col E u) (bad : ¬quiet M e col E word) :
    D ≤ (Fintype.card Q-Fintype.card I)+1 ∧
    ∀j<D,finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j)
       ≤ j+(Fintype.card Q-Fintype.card I+1-D) := by
  have floor:=floorRank M e col E inj onto (D-1) (fun w hw => (safe w (by omega)).2)
  have rank0 : finrank ℚ (hidden M col 0)=Fintype.card Q-Fintype.card B:=by rw [zeroHidden,ker_size col colorOnto]
  have bi:=Fintype.card_le_of_surjective E onto
  have iq:=Fintype.card_le_of_injective e inj
  have tail (j : ℕ) (jlt : j<D) :
      finrank ℚ (hidden M col (D-1))+(D-1-j)  ≤  finrank ℚ (hidden M col j) :=by
    have chain (k : ℕ) (jk : j ≤ k) (ke : k<D) :
        finrank ℚ (hidden M col k)+(k-j) ≤ finrank ℚ (hidden M col j) :=by
      induction k with
      | zero =>
        have z : j=0:=by omega
        subst j
        simp
      | succ k ih =>
        by_cases equal : j=k+1
        · rw [equal];simp
        · have prev:=ih (by omega) (by omega)
          have down:=Submodule.finrank_lt_finrank_of_lt (drops M e col E word len safe bad k ke)
          omega
    exact chain (D-1) (by omega) (by omega)
  have t0:=tail 0 pos
  refine ⟨by omega,?_⟩
  intro j jlt
  have t:=tail j jlt
  omega

theorem oneDrop (inj : Function.Injective e) (onto : Function.Surjective E) (colorOnto : Function.Surjective col)
    {D : ℕ} (word : List A) (len : word.length=D)
    (safe : ∀u : List A,u.length<D → quiet M e col E u) (bad : ¬quiet M e col E word)
    (room : Fintype.card Q-Fintype.card I+1-D+2 ≤ D) :
    let h:=Fintype.card Q-Fintype.card I+1-D
    ∃ j ≤ h,finrank ℚ (hidden M col (j+1))+1=finrank ℚ (hidden M col j) ∧
      finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j) ≤ 2*h := by
  let h:=Fintype.card Q-Fintype.card I+1-D
  have cap:=flagCap M e col E inj onto colorOnto (by omega) word len safe bad
  apply MooreFlag.pick
  · intro j hi;exact drops M e col E word len safe bad j (by omega)
  · have q:=cap.2 (h+1) (by omega)
    dsimp [h] at *;omega

#print axioms flagCap
#print axioms oneDrop
end CoarseReverseBudget
