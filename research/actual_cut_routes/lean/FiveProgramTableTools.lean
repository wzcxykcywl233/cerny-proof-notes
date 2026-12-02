import FiveProgram
/-! Combine the existing inverse layers for inexpensive multiplicity vectors
with concrete forward reset words for the remaining rows. -/
namespace FiveProgramTableTools
open WeightedFiveCheck FiveProgram
set_option maxRecDepth 65536
def choices9 := budgets.filter fun p => decide (p.1+p.2≤9)
def three9 (ws : List (List Nat)) (p : Nat × Nat) :=
  winsRank ws[p.1]! 2 &&& winsRank ws[p.2]! 3 &&& winsRank ws[min 5 (9-p.1-p.2)]! 4
def quick (ws : List (List Nat)) := choices9.foldl (fun mask p => mask ||| three9 ws p) 0
def covered (ws : List (List Nat)) (rare : List Nat) :=
  (quick ws ||| pack ((List.range 125).map (fun i => decide (i∈rare))))==fullmask
def Witness (g : List (List Nat)) (wi : Nat) := ∀ pi c : FiveFamilyCover.I,0<c.val →
  ∃ b,valid g (gate wi pi.val) (cheapRow c.val) b=true
def Tables (g : List (List Nat)) := ∃ (levels : List (List Nat)) (rare : List Nat),
  levels.length=5 ∧ (seed::levels).IsChain (fun a b => validStep g a b=true) ∧
  covered (seed::levels) rare=true ∧ ∀ wi∈rare,Witness g wi
theorem one (g : List (List Nat)) (wi : Nat) (base : List Nat) (ex : List (Nat × List Nat))
    (hc : special g wi base ex=true) : Witness g wi := fun pi c cp =>
  special_sound g wi base ex hc pi.val c.val pi.isLt c.isLt cp
theorem choose (ws : List (List Nat)) (rare : List Nat) (w : Fin 125)
    (hc : covered ws rare=true) : w.val∈rare ∨ (quick ws).testBit w.val=true := by
  have eq := beq_iff_eq.mp hc
  have yes := congrArg (fun z : Nat => z.testBit w.val) eq
  have full : fullmask.testBit w.val=true := (Nat.testBit_two_pow_sub_one 125 w.val).trans (decide_eq_true w.isLt)
  rw [full] at yes
  simpa [Nat.testBit_or,packed_bit,w.isLt,or_comm] using yes
theorem counts (ws : List (List Nat)) (wi : Fin 125) (yes : (quick ws).testBit wi.val=true) :
    ∃ i j k : Nat,i+j+k≤9 ∧ i≤5 ∧ j≤5 ∧ k≤5 ∧
      (winsRank ws[i]! 2).testBit wi.val=true ∧ (winsRank ws[j]! 3).testBit wi.val=true ∧
      (winsRank ws[k]! 4).testBit wi.val=true := by
  rcases (bit_union choices9 _ _ _).mp yes with no |⟨⟨i,j⟩,inside,bits⟩
  · simp at no
  · have hm := List.mem_filter.mp inside
    have sizes : i<6 ∧ j<6 := by simpa [budgets] using hm.1
    have sum : i+j≤9 := of_decide_eq_true hm.2
    refine ⟨i,j,min 5 (9-i-j),by omega,by omega,by omega,by omega,?_⟩
    simpa [three9,and_assoc] using bits
end FiveProgramTableTools
