import KernelSandwich

/-! Attach the cost to the actual ancestors that pass a compression without
a merger. A step may leave arbitrarily many unmerged fibres. -/
namespace KernelLineage
open Finset KernelTickets KernelSandwich
variable {Q α I J : Type*} [Fintype Q] [DecidableEq Q]

def single [DecidableEq J] (S : Finset I) (g : I → J) (j : J) :=
  if degree S g j=1 then 1 else 0

theorem pass [DecidableEq J] (S : Finset I) (g : I → J) (value : J → ℕ) :
    2*(∑ j∈S.image g,value j)≤∑ i∈S,2^(single S g (g i))*value (g i) := by
  classical
  rw [←sum_fiberwise_of_maps_to' (fun _ => mem_image_of_mem g) (fun j => 2^(single S g j)*value j),
    mul_sum]
  apply sum_le_sum;intro j hj
  rw [sum_const,Nat.nsmul_eq_mul]
  have jp:=positive S g hj
  change 2*value j≤degree S g j*(2^(single S g j)*value j)
  by_cases one : degree S g j=1
  · simp [single,one]
  · simp only [single,if_neg one,pow_zero,one_mul];exact Nat.mul_le_mul_right _ (by omega)

def finish (u : List α) : List (List α) → List α
  | [] => u
  | z::zs => finish (run u z) zs

def unary (M : DFA α Q) (u : List α) : List (List α) → Q → ℕ
  | [],_ => 0
  | z::zs,i => single (image M u) (next M u z) (next M u z i)+unary M (run u z) zs (next M u z i)

def energy (M : DFA α Q) (u : List α) (zs : List (List α)) := ∑ i∈image M u,2^(unary M u zs i)

theorem charge (M : DFA α Q) (u : List α) (z : List α) (zs : List (List α)) :
    2*energy M (run u z) zs≤energy M u (z::zs) := by
  have move:=pass (image M u) (next M u z) (fun y => 2^unary M (run u z) zs y)
  unfold energy;rw [actual]
  simpa only [unary,Nat.pow_add] using move

/-- Even if the route terminates at several images, every terminal fibre is paid. -/
theorem depth (M : DFA α Q) (u : List α) (zs : List (List α)) :
    2^zs.length*rank M (finish u zs)≤energy M u zs := by
  induction zs generalizing u with
  | nil => simp [energy,unary,finish,rank]
  | cons z zs ih =>
    have ch:=charge M u z zs
    have later:=Nat.mul_le_mul_left 2 (ih (run u z))
    simpa only [List.length_cons,Nat.pow_succ',Nat.mul_assoc,finish] using later.trans ch

def valid (B : ℕ) : List (List α) → Prop
  | [] => True
  | z::zs => z.length≤B ∧ valid B zs

/-- A raw-table physical estimate for every trace of actual sandwiches. -/
theorem cost (M : DFA α Q) (u : List α) (zs : List (List α)) (B : ℕ) (short : valid B zs) :
    ((finish u zs).length+B)*rank M (finish u zs)≤(u.length+B)*energy M u zs := by
  induction zs generalizing u with
  | nil => simp [energy,unary,finish,rank]
  | cons z zs ih =>
    obtain ⟨zl,rest⟩:=short
    have len : (run u z).length+B≤2*(u.length+B) := by simp only [run,List.length_append];omega
    have pay:=Nat.mul_le_mul_right (energy M (run u z) zs) len
    have charge:=Nat.mul_le_mul_left (u.length+B) (charge M u z zs)
    have identity : (2*(u.length+B))*energy M (run u z) zs=(u.length+B)*(2*energy M (run u z) zs) := by ring
    rw [identity] at pay
    exact (ih (run u z) rest).trans (pay.trans charge)

#print axioms depth
#print axioms cost
end KernelLineage
