import UnequalBlockSplit
import CoarsePhysicalSeed
import PaidTowerIteration

/-! Raw coarse-break interface and one-epoch arithmetic. -/
namespace UniformPhaseData
open Finset SaturatedRows CoarsePaid PaidBlockWalk PaidPartition PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget
open scoped Classical
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable [Fintype Q] [DecidableEq Q] (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

def diameter (N r h a t : ℕ) := (a-1)*(t+1)+(N-r)/h
def depth (B ex i : ℕ) := min B (ex/(2*2^i)+1)

theorem depth_pos {B : ℕ} (pos : 0<B) (ex i : ℕ) : 0<depth B ex i:=by
  exact lt_min pos (Nat.zero_lt_succ _)

theorem nextDepth (B ex i : ℕ) : depth B ex (i+1)=min (depth B ex i) (ex/(2*(2*2^i))+1) := by
  have pos : 0<2*2^i:=Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have le : 2*2^i≤2*(2*2^i):=by omega
  have sub : ex/(2*(2*2^i))+1≤ex/(2*2^i)+1:=by
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le pos).mpr
    exact (Nat.mul_le_mul_left _ le).trans (Nat.div_mul_le_self _ _)
  dsimp only [depth]
  rw [pow_succ,Nat.mul_comm (2^i) 2,min_assoc,min_eq_right sub]

def invariant (B : ℕ) := ∀u : Window A B,∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k)

def coarseSource (F : ℕ) := ∃(z : List A) (g : I → I),z.length≤F ∧ (∀i,M.evalFrom (e i) z=e (g i)) ∧
    ((∃(i k : I) (s : ℚ),E i≠E k ∧ 0<s ∧ push E (CoarsePhysicalSeed.defect g)=s • (atom (E i)-atom (E k))) ∨
      (push E (CoarsePhysicalSeed.defect g)=0 ∧ ∃i k,E i=E k ∧ E (g i)≠E (g k)))

def source (B L F : ℕ) :=
  (∃(z : List A) (g : I → I) (i k : I),z.length≤F ∧ Function.Injective g ∧
    (∀j,M.evalFrom (e j) z=e (g j)) ∧ E i=E k ∧ E (g i)≠E (g k)) ∨
  (invariant M e c E B ∧ ∃i k,E i≠E k ∧ roots M e (L+F) i k)

theorem fromRaw (onto : Function.Surjective E) (D B L F : ℕ) (short : B≤D) (v : List A)
    (decoder : ∀q,e (c q)=M.evalFrom q v) (allow : D+v.length≤F)
    (perms : ∀u : Window A D,Function.Injective (ret M e c u.val))
    (old : ∀b : C,clique M e L (block E b))
    (data : invariant M e c E D → coarseSource M e E F) : source M e c E B L F := by
  classical
  by_cases inv : invariant M e c E D
  · obtain ⟨z,g,cheap,phys,witness⟩:=data inv
    obtain ⟨i,k,apart,arrow⟩:=CoarsePhysicalSeed.coarse M e E onto L old z g phys witness
    exact Or.inr ⟨fun u => inv (PhysicalOrbitPrice.up short u),i,k,apart,
      CoarsePaid.mono arrow (Nat.add_le_add_left cheap L)⟩
  · unfold invariant at inv
    push Not at inv
    obtain ⟨u,i,k,same,split⟩:=inv
    apply Or.inl
    exact ⟨u.val++v,ret M e c u.val,i,k,(by simp;exact (Nat.add_le_add_right u.property _).trans allow),
      perms u,fun j => by rw [DFA.evalFrom_of_append,←decoder];rfl,same,split⟩

theorem blockLower (onto : Function.Surjective E) (B h : ℕ) (coh : coherent M e c E B h) :
    ∀b : C,h≤(block E b).card := by
  intro b;obtain ⟨i,rfl⟩:=onto b
  obtain ⟨D,big,same⟩:=coh i
  exact big.trans (card_le_card (fun k hk => (mem_block _ _ _).mpr (same k hk).1))

theorem epochCost (onto : Function.Surjective E) (B h t : ℕ) (pos : 0<h) (non : Nonempty C)
    (coh : coherent M e c E B h) (short : B≤(Fintype.card Q-Fintype.card I)/(2*h)+1) :
    let a:=Fintype.card C
    let P:=diameter (Fintype.card Q) (Fintype.card I) h a t
    (2*(B+t)+2*P+(a-1)*(t+1))*h≤3*(Fintype.card Q-Fintype.card I)+3*(Fintype.card I)*(t+1) := by
  intro a P
  have space:=DyadicRouteBill.blockCount E h pos (blockLower M e c E onto B h coh)
  apply BlockStageCost.capped _ _ _ _ _ _ _ (Fintype.card_pos_iff.mpr non) _ short le_rfl
  rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le pos).mp space

#print axioms fromRaw
#print axioms epochCost
end UniformPhaseData
