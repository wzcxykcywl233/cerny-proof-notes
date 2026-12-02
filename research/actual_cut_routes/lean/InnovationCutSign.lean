import InnovationTagged

/-! A target-dependent sign correction needs no stationary distribution.
Read the word from the right until a suffix changes the target weight. Its
first decreasing letter can be replaced at the current true preimage, using
only an inequality between actual original word lengths. -/
namespace InnovationCutSign
open Finset Module InnovationOrbit InnovationColumns InnovationPhysical
variable {I A J Q α : Type*} [Fintype I] [DecidableEq I]

def before (f : A → I → I) (w : List A) (S : Finset I) := pullback (fun i => walk f i w) S

theorem cons_before (f : A → I → I) (a : A) (u : List A) (S : Finset I) :
    before f (a::u) S=pullback (f a) (before f u S) := by
  classical
  apply Finset.ext
  intro i
  constructor
  · intro hi;exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
  · intro hi;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).2⟩

/-- A negative one-letter move at any true target admits a no-dearer
positive move there. No probabilities occur in this assumption. -/
def Switch (f : A → I → I) (m : I → ℕ) (price : A → ℕ) : Prop :=
  ∀ (T : Finset I) (g : A),mass m (pullback (f g) T) < mass m T →
    ∃ b,price b ≤ price g ∧ mass m T < mass m (pullback (f b) T)

theorem before_nil (f : A → I → I) (S : Finset I) : before f [] S=S := by
  apply Finset.ext;intro i
  exact ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem positive (f : A → I → I) (m : I → ℕ) (p : A → ℕ) (change : Switch f m p)
    (S : Finset I) (w : List A) (different : mass m (before f w S)≠mass m S) :
    ∃ u : List A,cost p u ≤ cost p w ∧ mass m S < mass m (before f u S) := by
  induction w with
  | nil =>
    exact (different (congrArg (mass m) (before_nil f S))).elim
  | cons g w ih =>
    by_cases moved : mass m (before f w S)≠mass m S
    · obtain ⟨u,ul,gain⟩ := ih moved
      exact ⟨u,ul.trans (by simp [cost]),gain⟩
    push Not at moved
    by_cases up : mass m S < mass m (before f (g::w) S)
    · exact ⟨g::w,le_rfl,up⟩
    have down : mass m (pullback (f g) (before f w S)) < mass m (before f w S) := by
      rw [←cons_before,moved];omega
    obtain ⟨b,bl,incr⟩ := change (before f w S) g down
    exact ⟨b::w,by simp [cost];omega,by rw [cons_before,←moved];exact incr⟩

theorem cost_mono {p c : A → ℕ} (le : ∀ g,p g ≤ c g) (w : List A) : cost p w ≤ cost c w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact Nat.add_le_add (le a) ih

theorem expand [Fintype J] (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i)
    (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ)) (control : InnovationTagged.Control f on D)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ) (p : A → ℕ)
    (upper : ∀ g,p g ≤ InnovationTagged.price a delta on g) (change : Switch f m p)
    (S : Finset I) (ne : S.Nonempty) (proper : S≠univ) :
    ∃ w : List A,mass m S < mass m (before f w S) ∧
      cost p w ≤ InnovationTagged.bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) := by
  classical
  obtain ⟨hn,posWord⟩ := observable f m pos S ne proper sync
  obtain ⟨u,ul,uh,nz⟩ := InnovationJoint.escape (fun i => operator (f i)) control.P on D (LinearMap.ker (measure m))
    control.cheap control.error (centered m S) hn posWord
  rw [LinearMap.mem_ker,measured] at nz
  have diff : mass m (before f u S)≠mass m S := by
    intro eq;change mass m (pullback (fun i => walk f i u) S)=mass m S at eq;simp [eq] at nz
  obtain ⟨w,wl,up⟩ := positive f m p change S u diff
  refine ⟨w,up,wl.trans ((cost_mono upper u).trans ?_)⟩
  rw [InnovationTagged.priced]
  simp only [Module.finrank_fintype_fun_eq_card] at ul uh
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ul) (sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (uh j)))

theorem reset [Fintype J] (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (on : J → A → Bool) (D : J → Submodule ℝ (I → ℝ))
    (control : InnovationTagged.Control f on D) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z)
    (a : ℕ) (delta : J → ℕ) (rtn : A → List α) (acts : ∀ g i,M.evalFrom (e i) (rtn g)=e (f g i))
    (upper : ∀ g,(rtn g).length ≤ InnovationTagged.price a delta on g) (change : Switch f m (fun g => (rtn g).length)) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+(mass m univ-m x)*InnovationTagged.bound (Fintype.card I) a delta (fun j => finrank ℝ (D j)) := by
  apply InnovationPhysical.reset M e v enters m _ x
  intro S ne proper
  obtain ⟨u,inc,cheap⟩ := expand f m pos on D control sync a delta _ upper change S ne proper
  obtain ⟨w,wl,act⟩ := realize M e f (fun g => (rtn g).length) (fun g => ⟨rtn g,le_rfl,acts g⟩) u
  exact ⟨_,inc,w,wl.trans cheap,fun i hi => ⟨walk f i u,(mem_filter.mp hi).2,act i⟩⟩

#print axioms positive
#print axioms expand
#print axioms reset
end InnovationCutSign
