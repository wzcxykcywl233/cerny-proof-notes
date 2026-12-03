import SuffixTarget
import KernelSandwich

/-! Close the actual small image by short sandwiches; all prices are in
the original alphabet. The only extra input is synchronization of the DFA. -/
namespace SuffixReset
open Finset SuffixTarget KernelSandwich
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

theorem raw (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (bad : Finset ℕ) (U : ℕ)
    (good : Extends M (KernelSandwich.image M v) bad U) :
    ∃ z : List A,M.IsSynchronizingWord z ∧
      z.length + (Fintype.card Q-1) ≤
        2^bad.card*(v.length+(rank M v-1)*U+(Fintype.card Q-1)) := by
  classical
  let R := KernelSandwich.image M v
  let b := bad.card
  have has : R.Nonempty := ⟨M.evalFrom M.start v,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨w,_,price,small⟩ := compress M R bad U good has
  have img : KernelSandwich.image M (v++w) = R.image (fun x => M.evalFrom x w) := by
    ext q
    simp [R,KernelSandwich.image,Finset.image_image,Function.comp_def,DFA.evalFrom_of_append]
  have low : rank M (v++w) ≤ b+1 := by
    rw [rank,img];simpa [b,Nat.add_comm] using small
  obtain ⟨z,hz,length⟩ := KernelSandwich.raw M sync b (fun s => rank M s ≤ b+1)
    (fun u hu z _ less => less.le.trans hu) (fun u hu high => (Nat.not_lt_of_ge hu high).elim) (v++w) low
  rw [KernelTickets.credit,if_pos low] at length
  have power : 2^(rank M (v++w)-1) ≤ 2^bad.card :=
    Nat.pow_le_pow_right (by decide : 0<2) (by change rank M (v++w)-1 ≤ b; omega)
  have cost : (v++w).length+(Fintype.card Q-1) ≤ v.length+(rank M v-1)*U+(Fintype.card Q-1) := by
    change w.length≤(rank M v-1)*U at price
    rw [List.length_append];omega
  exact ⟨z,hz,length.trans (Nat.mul_le_mul power cost)⟩

#print axioms raw
end SuffixReset
