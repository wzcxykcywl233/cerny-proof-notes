import Mathlib

/-! Pay a sequence of genuine compressions through the old fibres that
survive without a partner. The constant number of permitted survivors is
independent of the number of states or the size of a fibre. -/
namespace KernelTickets
open Finset
variable {I J : Type*} [DecidableEq J]

def degree (S : Finset I) (p : I → J) (y : J) := (S.filter (fun x => p x=y)).card

def unmerged (S : Finset I) (p : I → J) := (S.image p).filter (fun y => degree S p y=1)

theorem positive (S : Finset I) (p : I → J) {y : J} (hy : y∈S.image p) : 0<degree S p y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem double_le (S : Finset I) (p : I → J) :
    2*(S.image p).card ≤ S.card+(unmerged S p).card := by
  classical
  let T:=S.image p
  have total : ∑ y∈T,degree S p y=S.card := (card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem p)).symm
  have singles : ∑ y∈T,(if degree S p y=1 then 1 else 0)=(unmerged S p).card := by simp [unmerged,T]
  have each : ∀ y∈T,2 ≤ degree S p y+(if degree S p y=1 then 1 else 0) := by
    intro y hy;have pos:=positive S p hy;split <;> omega
  have pay := sum_le_sum each
  rw [sum_add_distrib,total,singles] at pay
  simpa [T,Nat.mul_comm] using pay

def credit (c k : ℕ) := if k ≤ c+1 then 2^(k-1) else 2^c*(k-c)

theorem credit_pos (c k : ℕ) : 0<credit c k := by
  unfold credit;split
  · positivity
  · apply Nat.mul_pos (by positivity);omega

theorem credit_step {c k j : ℕ} (pos : 0<j) (lt : j<k) (few : c+1<k → 2*j≤k+c) :
    2*credit c j ≤ credit c k := by
  by_cases ks : k≤c+1
  · have js : j≤c+1 := by omega
    have jj : 2*2^(j-1)=2^j := by rw [←Nat.pow_succ'];congr 1;omega
    rw [credit,if_pos js,credit,if_pos ks,jj]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [credit,credit,if_neg ks]
    by_cases js : j≤c+1
    · rw [if_pos js]
      have jj : 2^(j-1)≤2^c := Nat.pow_le_pow_right (by decide) (by omega)
      have kk : 2≤k-c := by omega
      calc 2*2^(j-1) ≤ 2*2^c := Nat.mul_le_mul_left _ jj
           _ = 2^c*2 := Nat.mul_comm _ _
           _ ≤ _ := Nat.mul_le_mul_left _ kk
    · rw [if_neg js]
      have ok := few (by omega)
      calc 2*(2^c*(j-c)) = 2^c*(2*(j-c)) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem pay {c k j t s N : ℕ} (pos : 0<j) (lt : j<k) (few : c+1<k → 2*j≤k+c)
    (cost : s ≤ 2*t+N+1) :
    credit c j*(s+N+1) ≤ credit c k*(t+N+1) := by
  have step:=credit_step pos lt few
  calc credit c j*(s+N+1) ≤ credit c j*(2*(t+N+1)) := Nat.mul_le_mul_left _ (by omega)
       _ = (2*credit c j)*(t+N+1) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ step

#print axioms double_le
#print axioms pay
end KernelTickets
