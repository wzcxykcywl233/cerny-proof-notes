import InnovationPhysical

/-! The cost of actual preimages can depend on their current integral
mass. Each attained mass is charged at most once and every skipped mass
is free. Physical correction words need only work on their true preimage. -/
namespace InnovationLevels
open Finset InnovationColumns
variable {I Q α : Type*} [Fintype I] [DecidableEq I]

noncomputable def back (M : DFA α Q) (e : I → Q) (w : List α) (S : Finset I) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ j∈S,M.evalFrom (e i) w=e j)

theorem mem_back (M : DFA α Q) (e : I → Q) (w : List α) (S : Finset I) (i : I) :
    i∈back M e w S ↔ ∃ j∈S,M.evalFrom (e i) w=e j := by
  classical
  simp [back]

def bank (L : ℕ → ℕ) (h M : ℕ) := ∑ i∈Ico h M,L i

theorem pay (L : ℕ → ℕ) {h k M : ℕ} (lt : h<k) (le : k ≤ M) : L h+bank L k M ≤ bank L h M := by
  have incl : insert h (Ico k M)⊆Ico h M := by
    intro i hi;rcases mem_insert.mp hi with rfl|hi
    · exact mem_Ico.mpr ⟨le_rfl,by omega⟩
    · obtain ⟨above,below⟩ := mem_Ico.mp hi;exact mem_Ico.mpr ⟨by omega,below⟩
  have total := sum_le_sum_of_subset_of_nonneg (f:=L) incl (by intros;omega)
  rw [sum_insert (show h∉Ico k M by simp [lt.not_ge])] at total
  exact total

theorem mass_mono (m : I → ℕ) {S T : Finset I} (sub : S⊆T) : mass m S ≤ mass m T :=
  sum_le_sum_of_subset_of_nonneg sub (by intros;omega)

theorem all (M : DFA α Q) (e : I → Q) (m : I → ℕ) (L : ℕ → ℕ)
    (step : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ u : List α,u.length ≤ L (mass m S) ∧
       mass m S < mass m (back M e u S)) (S : Finset I) (sn : S.Nonempty) :
    ∃ w : List α,w.length ≤ bank L (mass m S) (mass m univ) ∧ ∀ i,∃ j∈S,M.evalFrom (e i) w=e j := by
  classical
  have loop (d : ℕ) : ∀ X : Finset I,X.Nonempty → mass m univ-mass m X=d → ∃ w : List α,
      w.length ≤ bank L (mass m X) (mass m univ) ∧ ∀ i,∃ j∈X,M.evalFrom (e i) w=e j := by
    induction d using Nat.strong_induction_on with
    | h d prev =>
      intro X xn rem
      by_cases full : X=univ
      · exact ⟨[],by simp,fun i => ⟨i,full ▸ mem_univ _,rfl⟩⟩
      obtain ⟨u,ul,gain⟩ := step X xn full
      let T := back M e u X
      have inc : mass m X < mass m T := gain
      have tn : T.Nonempty := by by_contra! h;simp [h,mass] at inc
      have good := mass_mono m (subset_univ T)
      have d' : mass m univ-mass m T<d := by omega
      obtain ⟨v,vl,come⟩ := prev _ d' T tn rfl
      have money := pay L inc good
      refine ⟨v++u,by simp;omega,?_⟩
      intro i;obtain ⟨j,hj,aj⟩ := come i;obtain ⟨x,hx,ax⟩ := (mem_back M e u X j).mp hj
      exact ⟨x,hx,by rw [DFA.evalFrom_of_append,aj,ax]⟩
  exact loop _ S sn rfl

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (m : I → ℕ) (L : ℕ → ℕ) (step : ∀ S : Finset I,S.Nonempty → S≠univ →
      ∃ u : List α,u.length ≤ L (mass m S) ∧ mass m S < mass m (back M e u S)) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+bank L (m x) (mass m univ) := by
  obtain ⟨w,wl,act⟩ := all M e m L step {x} (singleton_nonempty x)
  refine ⟨v++w,⟨e x,fun q => ?_⟩,by simpa [mass] using Nat.add_le_add_left wl v.length⟩
  obtain ⟨i,eq⟩ := enters q;obtain ⟨j,hj,op⟩ := act i
  rw [DFA.evalFrom_of_append,eq,op,mem_singleton.mp hj]

#print axioms reset
end InnovationLevels
