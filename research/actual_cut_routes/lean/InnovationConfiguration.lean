import InnovationRelative
import InnovationAmortized

/-! Compute a separate price bound for each actual target from its cyclic
space, its unobservable part, and the surviving joint transition errors. -/
namespace InnovationConfiguration
open Finset Module InnovationColumns InnovationOrbit InnovationObservation InnovationPhysical
variable {I A J Q α : Type*} [Fintype I] [DecidableEq I]

noncomputable def score [Fintype J] (f : A → I → I) (m : I → ℕ) (S : Finset I)
    (D : J → Submodule ℝ (I → ℝ)) (a : ℕ) (delta : J → ℕ) :=
  let T g := operator (f g)
  let h := centered m S
  let C := cyclic T h
  let U := null T h (LinearMap.ker (measure m))
  let k := finrank ℝ C-finrank ℝ U-1
  k*a+∑ j,min k (finrank ℝ (C ⊓ D j : Submodule ℝ (I → ℝ))-finrank ℝ (U ⊓ D j : Submodule ℝ (I → ℝ)))*delta j

theorem witness [Fintype J] (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i)
    (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ)) (control : InnovationTagged.Control f on D)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ) (p : A → ℕ)
    (upper : ∀ g,p g ≤ InnovationTagged.price a delta on g) (S : Finset I) (ne : S.Nonempty) (proper : S≠univ) :
    ∃ w : List A,cost p w ≤ score f m S D a delta ∧ mass m (InnovationCutSign.before f w S)≠mass m S := by
  classical
  let T g := operator (f g)
  let h := centered m S
  let Z := LinearMap.ker (measure m)
  let C := cyclic T h
  let U := null T h Z
  have available := (observable f m pos S ne proper sync).2
  obtain ⟨w,wl,how,esc⟩ := InnovationRelative.escape T control.P on D Z U C inf_le_left
    (inf_le_right.trans (unseen_le T Z)) (null_closed T h Z) (closed T h) control.cheap control.error h (init T h) available
  refine ⟨w,(InnovationCutSign.cost_mono upper w).trans ?_,?_⟩
  · rw [InnovationTagged.priced]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ wl) (sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (how j)))
  · intro eq
    change mass m (pullback (fun i => walk f i w) S)=mass m S at eq
    change orbit (fun g => operator (f g)) (centered m S) w∉LinearMap.ker (measure m) at esc
    rw [LinearMap.mem_ker,measured] at esc;simp [eq] at esc

theorem compare [Fintype J] (f : A → I → I) (m : I → ℕ) (S : Finset I)
    (D : J → Submodule ℝ (I → ℝ)) (a : ℕ) (delta : J → ℕ) :
    score f m S D a delta ≤ InnovationTagged.bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) := by
  let C := cyclic (fun g => operator (f g)) (centered m S)
  let U := null (fun g => operator (f g)) (centered m S) (LinearMap.ker (measure m))
  let k := finrank ℝ C-finrank ℝ U-1
  have upper := C.finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at upper
  have ck : k ≤ Fintype.card I-1 := by dsimp [k];omega
  apply Nat.add_le_add (Nat.mul_le_mul_right a ck)
  apply sum_le_sum;intro j _
  apply Nat.mul_le_mul_right
  apply min_le_min ck
  exact (Nat.sub_le _ _).trans (Submodule.finrank_mono (show C ⊓ D j ≤ D j from inf_le_right))

theorem raw [Fintype J] (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (rtn : A → List α) (acts : ∀ g i,M.evalFrom (e i) (rtn g)=e (f g i))
    (on : Finset I → J → A → Bool) (D : Finset I → J → Submodule ℝ (I → ℝ))
    (controls : ∀ S,InnovationTagged.Control f (on S) (D S)) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z)
    (base : Finset I → ℕ) (delta : Finset I → J → ℕ)
    (upper : ∀ S g,(rtn g).length ≤ InnovationTagged.price (base S) (delta S) (on S) g)
    (L σ : ℕ → ℕ) (cap : ∀ S : Finset I,S.Nonempty → S≠univ → score f m S (D S) (base S) (delta S) ≤ L (mass m S))
    (repair : InnovationAmortized.Repairs M e f m (fun g => (rtn g).length) σ) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+InnovationLevels.bank (fun h => L h+σ h) (m x) (mass m univ) := by
  apply InnovationAmortized.reset M e v enters f m _ (fun g => ⟨rtn g,le_rfl,acts g⟩) L σ repair _ x
  intro S ne proper
  obtain ⟨w,wl,diff⟩ := witness f m pos (on S) (D S) (controls S) sync (base S) (delta S) _ (upper S) S ne proper
  exact ⟨w,wl.trans (cap S ne proper),diff⟩

theorem unseen_zero (f : A → I → I) (m : I → ℕ) (pos : 0 < mass m univ)
    (each : ∀ i,∃ w : List A,∀ j,walk f j w=i) :
    unseen (fun g => operator (f g)) (LinearMap.ker (measure m))=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  funext i
  obtain ⟨w,reset⟩ := each i
  have obs := (unseen_iff _ _ x).mp hx w
  rw [LinearMap.mem_ker,InnovationObservation.eval] at obs
  have c : orbit (fun g => operator (f g)) x w=fun _ => x i := funext (fun j => (InnovationColumns.eval _ _ _ j).trans (congrArg x (reset j)))
  rw [c] at obs
  change (∑ j,(m j:ℝ)*x i)=0 at obs
  rw [←Finset.sum_mul] at obs
  have total : (∑ j,(m j:ℝ))≠0 := by
    have np : (mass m univ:ℝ)≠0 := by exact_mod_cast pos.ne'
    simpa [mass] using np
  exact (mul_eq_zero.mp obs).resolve_left total

#print axioms witness
#print axioms raw
end InnovationConfiguration
