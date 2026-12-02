import InnovationOrbit

/-! A centered indicator of a true target subset. Its observation after a
word is exactly the change of the integral preimage weight multiplied by
the total weight. -/
namespace InnovationColumns
open Finset InnovationOrbit
variable {I A : Type*} [Fintype I] [DecidableEq I]

def pullback (f : I → I) (S : Finset I) : Finset I := univ.filter (fun i => f i∈S)

def mass (m : I → ℕ) (S : Finset I) := ∑ i∈S,m i

noncomputable def measure (m : I → ℕ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i,(m i:ℝ)*x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

def operator (f : I → I) : Module.End ℝ (I → ℝ) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def walk (f : A → I → I) (i : I) : List A → I
  | [] => i
  | a::u => walk f (f a i) u

theorem eval (f : A → I → I) (x : I → ℝ) (w : List A) (i : I) :
    orbit (fun a => operator (f a)) x w i=x (walk f i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons a u ih => exact ih (f a i)

noncomputable def centered (m : I → ℕ) (S : Finset I) (i : I) : ℝ :=
  (if i∈S then (mass m univ:ℝ) else 0)-(mass m S:ℝ)

theorem reading (m : I → ℕ) (S : Finset I) (f : I → I) :
    measure m (fun i => centered m S (f i))=(mass m univ:ℝ)*((mass m (pullback f S):ℝ)-(mass m S:ℝ)) := by
  classical
  change (∑ i,(m i:ℝ)*centered m S (f i))=_
  have first (i : I) : (m i:ℝ)*(if f i∈S then (mass m univ:ℝ) else 0)=(mass m univ:ℝ)*(if f i∈S then (m i:ℝ) else 0) := by
    by_cases hi : f i∈S <;> simp [hi,mul_comm]
  have weight : (∑ i,if f i∈S then (m i:ℝ) else 0)=(mass m (pullback f S):ℝ) := by
    simp [mass,pullback,sum_filter]
  simp only [centered,mul_sub,Finset.sum_sub_distrib,first,←Finset.mul_sum,←Finset.sum_mul,weight]
  have total : (∑ i,(m i:ℝ))=(mass m univ:ℝ) := by simp [mass]
  rw [total]

theorem initial (m : I → ℕ) (S : Finset I) : measure m (centered m S)=0 := by
  simpa [pullback] using reading m S id

theorem measured (f : A → I → I) (m : I → ℕ) (S : Finset I) (w : List A) :
    measure m (orbit (fun a => operator (f a)) (centered m S) w)=
      (mass m univ:ℝ)*((mass m (pullback (fun i => walk f i w) S):ℝ)-(mass m S:ℝ)) := by
  rw [show orbit (fun a => operator (f a)) (centered m S) w=(fun i => centered m S (walk f i w)) from funext (eval f _ w)]
  exact reading _ _ _

theorem mass_pos (m : I → ℕ) (pos : ∀ i,0 < m i) (S : Finset I) (ne : S.Nonempty) : 0 < mass m S :=
  sum_pos' (fun i _ => Nat.zero_le _) (by obtain ⟨i,hi⟩ := ne;exact ⟨i,hi,pos _⟩)

theorem mass_lt (m : I → ℕ) (pos : ∀ i,0 < m i) (S : Finset I) (proper : S≠univ) : mass m S < mass m univ := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,i∉S := by by_contra! all;exact proper (eq_univ_of_forall all)
  have inc := sum_le_sum_of_subset_of_nonneg (f:=m) (subset_univ (insert i S)) (by intros;omega)
  rw [sum_insert hi] at inc
  unfold mass;have := pos i;omega

theorem observable (f : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (S : Finset I)
    (ne : S.Nonempty) (proper : S≠univ) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) :
    centered m S≠0 ∧ ∃ w : List A,orbit (fun a => operator (f a)) (centered m S) w∉LinearMap.ker (measure m) := by
  classical
  have small := mass_lt m pos S proper
  have non := mass_pos m pos S ne
  have total : 0<(mass m univ:ℝ) := by exact_mod_cast (show 0 < mass m univ by omega)
  constructor
  · obtain ⟨i,hi⟩ := ne
    intro eq
    have h := congrFun eq i
    simp [centered,hi] at h
    have neMass : (mass m univ:ℝ)≠(mass m S:ℝ) := by exact_mod_cast (show mass m univ≠mass m S by omega)
    exact neMass (sub_eq_zero.mp h)
  · obtain ⟨w,z,hz⟩ := sync
    refine ⟨w,?_⟩
    rw [LinearMap.mem_ker,measured]
    by_cases inside : z∈S
    · have pb : pullback (fun i => walk f i w) S=univ := by ext i;simp [pullback,hz,inside]
      rw [pb];exact mul_ne_zero total.ne' (sub_ne_zero.mpr (by exact_mod_cast (show mass m univ≠mass m S by omega)))
    · have pb : pullback (fun i => walk f i w) S=∅ := by ext i;simp [pullback,hz,inside]
      rw [pb];have nil : mass m ∅=0 := by simp [mass]
      rw [nil,Nat.cast_zero,zero_sub]
      exact mul_ne_zero total.ne' (neg_ne_zero.mpr (by exact_mod_cast non.ne'))

#print axioms observable
end InnovationColumns
