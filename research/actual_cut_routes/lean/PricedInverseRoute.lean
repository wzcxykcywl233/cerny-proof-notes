import CoarsePaid
import PhysicalRouteBill

/-! Real target-dependent extension choices produce a single real reset
word. The price function can charge different first-cut levels at
different cardinalities; the word is constructed by strong induction. -/
namespace PricedInverseRoute
open Finset CoarsePaid
variable {A Q : Type*} [DecidableEq Q] (M : DFA A Q) (R : Finset Q)

def pre (w : List A) (T : Finset Q) := R.filter (fun x => M.evalFrom x w∈T)

def extendsAt (f : ℕ → ℕ) := ∀T : Finset Q,T⊆R → T.Nonempty → T.card<R.card →
  ∃ u : List A,u.length≤f T.card ∧ Within M (↑R) u ∧ T.card<(pre M R u T).card

theorem finish (f : ℕ → ℕ) (each : extendsAt M R f) (T : Finset Q) (inside : T⊆R) (has : T.Nonempty) :
    ∃w : List A,Within M (↑R) w ∧ (∀x∈R,M.evalFrom x w∈T) ∧
      w.length≤ ∑ m ∈ Ico T.card R.card,f m := by
  classical
  by_cases eq : T=R
  · exact ⟨[],fun _ hx => hx,fun _ hx => eq.symm ▸ hx,by simp⟩
  · have lt : T.card<R.card:=card_lt_card (lt_of_le_of_ne inside eq)
    obtain ⟨u,price,closed,big⟩:=each T inside has lt
    let U:=pre M R u T
    have sub : U⊆R:=filter_subset _ _
    have nonempty : U.Nonempty:=card_pos.mp (Nat.zero_lt_of_lt big)
    have term : R.card-U.card<R.card-T.card:=by have:=card_le_card sub;change T.card<U.card at big;omega
    obtain ⟨w,safe,reach,cost⟩:=finish f each U sub nonempty
    refine ⟨w++u,within_append safe closed,?_,?_⟩
    · intro x hx;rw [DFA.evalFrom_of_append];exact (mem_filter.mp (reach x hx)).2
    · have lower : Ico U.card R.card ⊆ Ico (T.card+1) R.card := by
        intro m val
        have bounds:=mem_Ico.mp val
        exact mem_Ico.mpr ⟨big.trans_le bounds.1,bounds.2⟩
      have cap:=Finset.sum_le_sum_of_subset (f:=f) lower
      rw [List.length_append,sum_eq_sum_Ico_succ_bot lt]
      omega
termination_by R.card-T.card
decreasing_by exact term

theorem reset (v : List A) (entry : ∀q,M.evalFrom q v∈R) (f : ℕ → ℕ) (each : extendsAt M R f) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+∑m∈Ico 1 R.card,f m := by
  let p:=M.evalFrom M.start v
  obtain ⟨w,_,reach,price⟩:=finish M R f each {p} (singleton_subset_iff.mpr (entry M.start)) (singleton_nonempty _)
  refine ⟨v++w,⟨p,?_⟩,?_⟩
  · intro x;rw [DFA.evalFrom_of_append];exact mem_singleton.mp (reach _ (entry x))
  · simpa using Nat.add_le_add_left price v.length

theorem uniform (v : List A) (entry : ∀q,M.evalFrom q v∈R) (L K special : ℕ)
    (normal width : ℕ → ℕ) (cost : ∀i∈range L,normal i*2^i ≤ K)
    (thick : ∀i∈range L,2^i ≤ width i)
    (each : extendsAt M R (fun m => ∑ i∈range L,(normal i + if width i∣m then special else 0))) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+2*R.card*K+2*R.card*special := by
  classical
  let X:=Ico 1 R.card
  have subset : X⊆Icc 1 R.card:=by
    intro a h;exact mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩
  obtain ⟨z,sync,len⟩:=reset M R v entry _ each
  have per (i : ℕ) :
      (∑ m∈X,(normal i+if width i∣m then special else 0))=
      X.card*normal i+(X.filter fun m => width i∣m).card*special := by
    rw [sum_add_distrib,←sum_filter];simp
  have sum : (∑m∈X,∑i∈range L,(normal i+if width i∣m then special else 0))≤2*R.card*K+2*R.card*special := by
    rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => per i)]
    exact DyadicRouteBill.total L K special R.card X subset normal width cost thick
  exact ⟨z,sync,by dsimp [X] at sum;omega⟩

#print axioms finish
#print axioms reset
#print axioms uniform
end PricedInverseRoute
