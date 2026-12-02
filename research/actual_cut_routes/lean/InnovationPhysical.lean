import InnovationColumns
import FormalConjecturesForMathlib.Computability.DFA

/-! Lift labelled return words to the actual transition table, then prepend
strictly expanding sections until the initial singleton covers all labels. -/
namespace InnovationPhysical
open Finset InnovationColumns
variable {I A Q α : Type*} [Fintype I] [DecidableEq I]

def cost (p : A → ℕ) (w : List A) : ℕ := (w.map p).sum

theorem realize (M : DFA α Q) (e : I → Q) (f : A → I → I) (p : A → ℕ)
    (raw : ∀ a,∃ v : List α,v.length ≤ p a ∧ ∀ i,M.evalFrom (e i) v=e (f a i)) (w : List A) :
    ∃ u : List α,u.length ≤ cost p w ∧ ∀ i,M.evalFrom (e i) u=e (walk f i w) := by
  induction w with
  | nil => exact ⟨[],by simp [cost],fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨v,vl,act⟩ := raw a;obtain ⟨u,ul,rest⟩ := ih
    exact ⟨v++u,by simp [cost] at ul ⊢;omega,fun i => by rw [DFA.evalFrom_of_append,act,rest];rfl⟩

def Price (a c : ℕ) (b : A → Bool) (x : A) := a + if b x then c-a else 0

theorem priced (a c : ℕ) (b : A → Bool) (w : List A) :
    cost (Price a c b) w=w.length*a+InnovationOrbit.high b w*(c-a) := by
  induction w with
  | nil => simp [cost,InnovationOrbit.high]
  | cons x w ih =>
    cases val : b x <;> simp [cost,Price,InnovationOrbit.high,val,Nat.succ_mul,cost] at ih ⊢ <;> omega

theorem all (M : DFA α Q) (e : I → Q) (m : I → ℕ) (L : ℕ)
    (step : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ T : Finset I,mass m S < mass m T ∧
       ∃ u : List α,u.length ≤ L ∧ ∀ i∈T,∃ j∈S,M.evalFrom (e i) u=e j)
    (S : Finset I) (sn : S.Nonempty) : ∃ w : List α,
    w.length ≤ (mass m univ-mass m S)*L ∧ ∀ i,∃ j∈S,M.evalFrom (e i) w=e j := by
  classical
  have le (T : Finset I) : mass m T ≤ mass m univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (by intros;omega)
  have iterate (d : ℕ) : ∀ X : Finset I,X.Nonempty → mass m univ-mass m X=d → ∃ w : List α,
      w.length ≤ d*L ∧ ∀ i,∃ j∈X,M.evalFrom (e i) w=e j := by
    induction d using Nat.strong_induction_on with
    | h d prev =>
      intro X xn rem
      by_cases full : X=univ
      · exact ⟨[],by simp,fun i => ⟨i,full ▸ mem_univ _,rfl⟩⟩
      obtain ⟨T,inc,u,ul,land⟩ := step X xn full
      have tn : T.Nonempty := by by_contra! h;simp [h,mass] at inc
      have good := le T
      have d' : mass m univ-mass m T<d := by omega
      obtain ⟨v,vl,come⟩ := prev _ d' T tn rfl
      refine ⟨v++u,?_,?_⟩
      · have bound := Nat.mul_le_mul_right L (show (mass m univ-mass m T)+1 ≤ d by omega)
        rw [Nat.succ_mul] at bound;simp;omega
      · intro i;obtain ⟨j,hj,aj⟩ := come i;obtain ⟨x,hx,ax⟩ := land j hj
        exact ⟨x,hx,by rw [DFA.evalFrom_of_append,aj,ax]⟩
  exact iterate _ S sn rfl

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (lands : ∀ q,∃ i,M.evalFrom q v=e i)
    (m : I → ℕ) (L : ℕ) (x : I)
    (step : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ T : Finset I,mass m S < mass m T ∧
       ∃ u : List α,u.length ≤ L ∧ ∀ i∈T,∃ j∈S,M.evalFrom (e i) u=e j) :
    ∃ u : List α,M.IsSynchronizingWord u ∧ u.length ≤ v.length+(mass m univ-m x)*L := by
  obtain ⟨w,wl,all'⟩ := all M e m L step {x} (singleton_nonempty x)
  refine ⟨v++w,⟨e x,fun q => ?_⟩,by simpa [mass] using Nat.add_le_add_left wl v.length⟩
  obtain ⟨i,eq⟩ := lands q
  obtain ⟨y,hy,ay⟩ := all' i
  rw [DFA.evalFrom_of_append,eq,ay,mem_singleton.mp hy]

#print axioms reset
end InnovationPhysical
