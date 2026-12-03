import PaidInverseCut
import DyadicRouteBill

/-! First-cut charging on canonical paid partitions. The final hypothesis
is a tower of paid budgets, not a preselected route or a list of words. -/
namespace FirstPaidCut
open scoped Classical
open Finset SaturatedRows CoarsePaid PaidPartition DyadicRouteBill
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q)

def cut (U : ℕ) (T : Finset Q) := ∃i k : R,i.val∈T ∧ k.val∉T ∧ paidRel M (Subtype.val : R → Q) U i k

theorem noCutDivides (U width : ℕ) (T : Finset Q) (sub : T⊆R) (uncut : ¬cut M R U T)
    (sizes : ∀i : R,(univ.filter fun k : R => paidRel M (Subtype.val : R → Q) U k i).card=width) :
    width∣T.card := by
  classical
  let C:=PaidPartition.Class M (Subtype.val : R → Q) U
  let _ : Fintype C:=Fintype.ofFinite _
  let E:R→C:=label M (Subtype.val : R → Q) U
  let S:=univ.filter fun i : R => i.val∈T
  let used:=S.image E
  have full : (univ.filter fun i : R => E i∈used)=S := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro enters
      obtain ⟨p,hp,eq⟩:=mem_image.mp enters
      by_contra missed
      apply uncut
      refine ⟨p,i,(mem_filter.mp hp).2,?_,Quotient.exact eq⟩
      intro positive
      exact missed (mem_filter.mpr ⟨mem_univ _,positive⟩)
    · intro hi;exact mem_image_of_mem E hi
  have all (b : C) : (univ.filter fun k : R => E k=b).card=width :=by
    obtain ⟨i,rfl⟩:=Quotient.mk_surjective b
    have same : (univ.filter fun k : R => E k=E i)=(univ.filter fun k : R => paidRel M (Subtype.val : R → Q) U k i) := by
      ext k
      simp only [mem_filter,mem_univ,true_and]
      exact Quotient.eq
    change (univ.filter fun k : R => E k=E i).card=width
    rw [same,sizes i]
  have sameSize : S.card=T.card:=by
    have img : S.image Subtype.val=T:=by
      ext q
      constructor
      · rintro h;obtain ⟨i,hi,rfl⟩:=mem_image.mp h;exact (mem_filter.mp hi).2
      · intro h;exact mem_image.mpr ⟨⟨q,sub h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [←img,card_image_of_injective _ Subtype.val_injective]
  have div:=unionDivisible E width all used
  rwa [full,sameSize] at div

theorem reset (v : List A) (entry : ∀q,M.evalFrom q v∈R) (L K special : ℕ)
    (U normal width : ℕ → ℕ) (event : ℕ → Bool) (initial : U 0=0)
    (cost : ∀i∈range L,normal i*2^i≤K) (thick : ∀i∈range L,2^i ≤ width i)
    (step : ∀i∈range L,U (i+1)≤U i+normal i+(if event i then special else 0))
    (equal : ∀i∈range L,event i=true → ∀p : R,(univ.filter fun k : R => paidRel M (Subtype.val : R → Q) (U i) k p).card=width i)
    (last : ∀p q : R,paidRel M (Subtype.val : R → Q) (U L) p q) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+2*R.card*K+2*R.card*special := by
  classical
  apply PaidInverseCut.reset M R v entry L K special normal width cost thick
  intro T sub has small
  obtain ⟨p,hp⟩:=has
  obtain ⟨q,hq,miss⟩ : ∃q∈R,q∉T:=by
    by_contra! cover
    have eq:=Subset.antisymm sub cover
    rw [eq] at small;omega
  have existsCut : ∃j,cut M R (U j) T:=⟨L,⟨p,sub hp⟩,⟨q,hq⟩,hp,miss,last _ _⟩
  let n:=Nat.find existsCut
  have upper : n≤L:=Nat.find_min' existsCut ⟨⟨p,sub hp⟩,⟨q,hq⟩,hp,miss,last _ _⟩
  let fee (i : ℕ):=normal i+(if width i∣T.card then special else 0)
  have price (j : ℕ) (le : j≤n) : U j≤∑i∈range j,fee i := by
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      have earlier : j<n:=by omega
      have inRange : j∈range L:=mem_range.mpr (by omega)
      have pay:=step j inRange
      have before:=ih earlier.le
      have bound : (if event j then special else 0)≤(if width j∣T.card then special else 0) := by
        by_cases exc : event j=true
        · have uncut : ¬cut M R (U j) T:=Nat.find_min existsCut earlier
          have yes:=noCutDivides M R (U j) (width j) T sub uncut (equal j inRange exc)
          simp [exc,yes]
        · simp [exc]
      rw [sum_range_succ]
      change U (j+1) ≤ (∑i∈range j,fee i)+(normal j+if width j∣T.card then special else 0)
      omega
  obtain ⟨i,k,hi,hk,pair⟩ : cut M R (U n) T:=Nat.find_spec existsCut
  have less:=Finset.sum_le_sum_of_subset (f:=fee) (range_mono upper)
  exact ⟨i,k,hi,hk,CoarsePaid.mono pair.1 ((price n le_rfl).trans less)⟩

#print axioms noCutDivides
#print axioms reset
end FirstPaidCut
