import InnovationCutSign
import InnovationLevels

/-! One correction per mass level, priced in the original transition table.
The correction may visit states outside the core and need not induce a map
of the entire core. Its successful preimage is taken in the actual table. -/
namespace InnovationAmortized
open Finset Module InnovationOrbit InnovationColumns InnovationPhysical InnovationCutSign InnovationLevels
variable {I A J Q α : Type*} [Fintype I] [DecidableEq I]

def Repairs (M : DFA α Q) (e : I → Q) (f : A → I → I) (m : I → ℕ) (p : A → ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ (T : Finset I) (g : A),mass m (pullback (f g) T) < mass m T →
    ∃ z : List α,z.length ≤ p g+σ (mass m T) ∧ mass m T < mass m (back M e z T)

theorem positive (M : DFA α Q) (e : I → Q) (f : A → I → I) (m : I → ℕ) (p : A → ℕ)
    (rtn : ∀ g,∃ z : List α,z.length ≤ p g ∧ ∀ i,M.evalFrom (e i) z=e (f g i))
    (σ : ℕ → ℕ) (repair : Repairs M e f m p σ) (S : Finset I) (w : List A)
    (different : mass m (before f w S)≠mass m S) :
    ∃ u : List α,u.length ≤ cost p w+σ (mass m S) ∧ mass m S < mass m (back M e u S) := by
  induction w with
  | nil =>
    exact (different (congrArg (mass m) (before_nil f S))).elim
  | cons g w ih =>
    by_cases moved : mass m (before f w S)≠mass m S
    · obtain ⟨u,ul,gain⟩ := ih moved
      exact ⟨u,by simp [cost] at ul ⊢;omega,gain⟩
    push Not at moved
    by_cases up : mass m S < mass m (before f (g::w) S)
    · obtain ⟨v,vl,act⟩ := realize M e f p rtn (g::w)
      have incl : before f (g::w) S⊆back M e v S := by
        intro i hi
        exact (mem_back _ _ _ _ _).mpr ⟨walk f i (g::w),(mem_filter.mp hi).2,act i⟩
      exact ⟨v,by omega,up.trans_le (mass_mono m incl)⟩
    have down : mass m (pullback (f g) (before f w S)) < mass m (before f w S) := by
      rw [←cons_before,moved];omega
    obtain ⟨z,zl,larger⟩ := repair _ g down
    obtain ⟨v,vl,act⟩ := realize M e f p rtn w
    have incl : back M e z (before f w S)⊆back M e (z++v) S := by
      intro i hi;obtain ⟨j,hj,aj⟩ := (mem_back _ _ _ _ _).mp hi
      refine (mem_back _ _ _ _ _).mpr ⟨walk f j w,(mem_filter.mp hj).2,?_⟩
      rw [DFA.evalFrom_of_append,aj,act]
    rw [moved] at zl larger
    exact ⟨z++v,by simp [cost] at vl ⊢;omega,larger.trans_le (mass_mono m incl)⟩

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (p : A → ℕ)
    (rtn : ∀ g,∃ z : List α,z.length ≤ p g ∧ ∀ i,M.evalFrom (e i) z=e (f g i))
    (L σ : ℕ → ℕ) (repair : Repairs M e f m p σ)
    (witness : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ u : List A,
       cost p u ≤ L (mass m S) ∧ mass m (before f u S)≠mass m S) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+bank (fun h => L h+σ h) (m x) (mass m univ) := by
  apply InnovationLevels.reset M e v enters m _ _ x
  intro S ne proper
  obtain ⟨u,wl,diff⟩ := witness S ne proper
  obtain ⟨w,ul,inc⟩ := positive M e f m p rtn σ repair S u diff
  exact ⟨w,by omega,inc⟩

theorem nonzero [Fintype J] (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i)
    (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ)) (control : InnovationTagged.Control f on D)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ) (p : A → ℕ) (upper : ∀ g,p g ≤ InnovationTagged.price a delta on g)
    (S : Finset I) (ne : S.Nonempty) (proper : S≠univ) :
    ∃ u : List A,cost p u ≤ InnovationTagged.bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) ∧ mass m (before f u S)≠mass m S := by
  classical
  obtain ⟨hn,possible⟩ := observable f m pos S ne proper sync
  obtain ⟨u,ul,uh,nz⟩ := InnovationJoint.escape (fun i => operator (f i)) control.P on D (LinearMap.ker (measure m))
    control.cheap control.error (centered m S) hn possible
  rw [LinearMap.mem_ker,measured] at nz
  refine ⟨u,(cost_mono upper u).trans ?_,?_⟩
  · rw [InnovationTagged.priced]
    simp only [Module.finrank_fintype_fun_eq_card] at ul uh
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ul) (sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (uh j)))
  · intro eq;change mass m (pullback (fun i => walk f i u) S)=mass m S at eq;simp [eq] at nz

/-- The pricing profile and the linear certificates may be chosen anew from
    the actual current target. Corrections use actual word lengths. -/
theorem raw [Fintype J] (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (rtn : A → List α) (acts : ∀ g i,M.evalFrom (e i) (rtn g)=e (f g i))
    (on : Finset I → J → A → Bool) (D : Finset I → J → Submodule ℝ (I → ℝ))
    (controls : ∀ S,InnovationTagged.Control f (on S) (D S)) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z)
    (base : Finset I → ℕ) (delta : Finset I → J → ℕ)
    (upper : ∀ S g,(rtn g).length ≤ InnovationTagged.price (base S) (delta S) (on S) g)
    (L σ : ℕ → ℕ) (cap : ∀ S : Finset I,S.Nonempty → S≠univ → InnovationTagged.bound (Fintype.card I) (base S) (delta S) (fun j => finrank ℝ (D S j)) ≤ L (mass m S))
    (repair : Repairs M e f m (fun g => (rtn g).length) σ) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+bank (fun h => L h+σ h) (m x) (mass m univ) := by
  apply reset M e v enters f m _ (fun g => ⟨rtn g,le_rfl,acts g⟩) L σ repair _ x
  intro S ne proper
  obtain ⟨w,wl,diff⟩ := nonzero f m pos (on S) (D S) (controls S) sync (base S) (delta S) _ (upper S) S ne proper
  exact ⟨w,wl.trans (cap S ne proper),diff⟩

#print axioms positive
#print axioms reset
#print axioms raw
end InnovationAmortized
