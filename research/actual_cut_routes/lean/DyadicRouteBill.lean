import Mathlib

/-! Actual block-union sizes pay an exceptional layer only at multiples of
its common size. The sizes on a strict augmentation route are distinct. -/
namespace DyadicRouteBill
open Finset
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

theorem blockCount (E : I → C) (h : ℕ) (pos : 0<h)
    (sizes : ∀b,h≤(univ.filter fun i => E i=b).card) : Fintype.card C ≤ Fintype.card I/h := by
  classical
  apply (Nat.le_div_iff_mul_le pos).mpr
  have cmp:=Finset.sum_le_sum (s:=univ) (fun (b : C) _ => sizes b)
  have cover : (univ : Finset I).card= ∑ b : C,(univ.filter fun i => E i=b).card :=
    card_eq_sum_card_fiberwise (by simp)
  simpa [←cover] using cmp

theorem unionDivisible (E : I → C) (k : ℕ) (equal : ∀b,(univ.filter fun i => E i=b).card=k)
    (T : Finset C) : k ∣ (univ.filter fun i => E i∈T).card := by
  classical
  let S:=univ.filter fun i => E i∈T
  have cover : S.card= ∑ b∈T,(S.filter fun i => E i=b).card :=
    card_eq_sum_card_fiberwise (fun i hi => (mem_filter.mp hi).2)
  have count (b : C) (hb : b∈T) : (S.filter fun i => E i=b).card=k := by
    rw [←equal b]
    congr 1;ext i;simp [S];grind
  change k ∣ S.card
  rw [cover,Finset.sum_congr rfl count]
  simpa using (dvd_mul_left k T.card)

theorem multiples (X : Finset ℕ) (k r : ℕ) (pos : 0<k) (rangeX : X⊆Icc 1 r) :
    (X.filter fun s => k∣s).card ≤ r/k := by
  let T:=X.filter fun s => k∣s
  let div (s : ℕ):=s/k
  have inj : Set.InjOn div (T : Set ℕ) := by
    intro a ha b hb eq
    have aeq : a/k*k=a:=Nat.div_mul_cancel (mem_filter.mp ha).2
    have beq : b/k*k=b:=Nat.div_mul_cancel (mem_filter.mp hb).2
    change a/k=b/k at eq
    exact aeq.symm.trans ((congrArg (fun m : ℕ => m*k) eq).trans beq)
  have sub : T.image div ⊆ Icc 1 (r/k) := by
    rintro z hz
    obtain ⟨s,hs,rfl⟩:=mem_image.mp hz
    have rangeS:=mem_Icc.mp (rangeX (mem_filter.mp hs).1)
    have mul : s/k*k=s:=Nat.div_mul_cancel (mem_filter.mp hs).2
    change s/k∈Icc _ _
    apply mem_Icc.mpr
    refine ⟨?_,Nat.div_le_div_right rangeS.2⟩
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_mul] at mul;omega
  have card:=card_le_card sub
  rw [card_image_of_injOn inj] at card
  simpa [T,Nat.card_Icc] using card

theorem dyadic (L K : ℕ) : (∑ i∈range L,K/2^i)≤2*K := by
  induction L generalizing K with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ']
    have same (i : ℕ) : K/2^(i+1)=(K/2)/2^i := by rw [pow_succ,Nat.mul_comm,←Nat.div_div_eq_div_mul]
    simp_rw [same]
    simp only [pow_zero,Nat.div_one]
    have bound:=ih (K/2)
    omega

theorem total (L K T r : ℕ) (X : Finset ℕ) (rangeX : X⊆Icc 1 r)
    (cost size : ℕ → ℕ) (normal : ∀i∈range L,cost i*2^i≤K)
    (thick : ∀i∈range L,2^i ≤ size i) :
    (∑ i∈range L, (X.card*cost i + (X.filter fun s => size i ∣ s).card*T))
    ≤2*r*K+2*r*T := by
  have small : X.card≤r:=by simpa [Nat.card_Icc] using card_le_card rangeX
  have dec (i : ℕ) (hi : i∈range L) : cost i ≤ K/2^i :=
    (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (normal i hi)
  have count (i : ℕ) (hi : i∈range L) : (X.filter fun s => size i ∣ s).card ≤r/2^i := by
    have unit : 0<2^i:=pow_pos (by decide) _
    have h:=thick i hi
    have bound:=multiples X (size i) r (by omega) rangeX
    apply bound.trans
    apply (Nat.le_div_iff_mul_le unit).mpr
    exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _)
  have always:=Finset.sum_le_sum (s:=range L) (fun i hi => Nat.mul_le_mul small (dec i hi))
  have sometimes:=Finset.sum_le_sum (s:=range L) (fun i hi => Nat.mul_le_mul_right T (count i hi))
  simp only [←Finset.mul_sum] at always
  simp only [←Finset.sum_mul] at sometimes
  have a:=always.trans (Nat.mul_le_mul_left r (dyadic L K))
  have b:=sometimes.trans (Nat.mul_le_mul_right T (dyadic L r))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  convert Nat.add_le_add a b using 1 <;> ring

#print axioms blockCount
#print axioms unionDivisible
#print axioms total
end DyadicRouteBill
