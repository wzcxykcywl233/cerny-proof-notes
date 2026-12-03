import PaidBlockWalk

/-! The positive paid cone contains every signed physical row whose
total on each already paid block is zero. -/
namespace PaidFibreKernel
open Finset SaturatedRows CoarsePaid PaidBlockWalk
variable {A I C Q : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (E : I → C)

theorem pointExpansion {D : Type*} [Fintype D] (x : Row D) : x=∑ i : D,x i • atom i := by
  classical
  ext j
  simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,Finsupp.smul_apply]

theorem pushedExpansion {D T : Type*} [Fintype D] (f : D → T) (x : Row D) :
    push f x=∑ i : D,x i • atom (f i) := by
  conv_lhs => rw [pointExpansion x]
  simp only [map_sum,map_smul,push_atom]

theorem pushTwice {D B T : Type*} [Fintype D] (f : D → B) (g : B → T) (x : Row D) :
    push g (push f x)=push (g ∘ f) x := by
  rw [pushedExpansion f x,pushedExpansion (g ∘ f) x]
  simp only [map_sum,map_smul,push_atom,Function.comp_apply]

theorem paidSum {D : Type*} (L : ℕ) (S : Finset D) (y : D → Row Q)
    (ok : ∀i∈S,Paid M e (Set.range e) L (y i)) : Paid M e (Set.range e) L (∑i∈S,y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Paid.zero : Paid M e (Set.range e) L 0)
  | @insert d s out ih =>
    rw [sum_insert out]
    exact .add (ok _ (mem_insert_self ..)) (ih (fun k hk => ok _ (mem_insert_of_mem hk)))

theorem kernel (onto : Function.Surjective E) (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (x : Row I) (zero : push E x=0) : Paid M e (Set.range e) L (push e x) := by
  classical
  let pick:=Function.surjInv onto
  let anchor (i : I):=pick (E i)
  have each (i : I) : Paid M e (Set.range e) L (x i • (atom (e i)-atom (e (anchor i)))) := by
    have a : i∈block E (E i):=by simp
    have b : anchor i∈block E (E i):=(mem_block _ _ _).mpr (Function.rightInverse_surjInv onto _)
    by_cases positive : 0≤x i
    · exact .scale _ positive (old _ _ a _ b)
    · have reversed:=Paid.scale (-(x i)) (neg_nonneg.mpr (le_of_not_ge positive)) (old _ _ b _ a)
      simpa only [neg_smul,←smul_neg,neg_sub] using reversed
  have neutral : push (e ∘ anchor) x=0 := by
    change push ((e ∘ pick) ∘ E) x=0
    rw [←pushTwice,zero,map_zero]
  have value : (∑ i : I,x i • (atom (e i)-atom (e (anchor i))))=push e x := by
    rw [pushedExpansion] at neutral ⊢
    simp only [Function.comp_apply] at neutral
    simp only [smul_sub,Finset.sum_sub_distrib,neutral,sub_zero]
  rw [←value]
  exact paidSum M e L univ _ (fun i _ => each i)

theorem signedRoot (onto : Function.Surjective E) (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (i k : I) (x : Row I) (available : Paid M e (Set.range e) L (push e x))
    (same : push E x=atom (E i)-atom (E k)) :
    Paid M e (Set.range e) L (atom (e i)-atom (e k)) := by
  have neutral : push E (atom i-atom k-x)=0 :=by simp only [map_sub,push_atom,same,sub_self]
  have pad:=kernel M e E onto L old _ neutral
  simpa only [map_sub,push_atom,sub_add_cancel] using Paid.add pad available

#print axioms kernel
#print axioms signedRoot
end PaidFibreKernel
