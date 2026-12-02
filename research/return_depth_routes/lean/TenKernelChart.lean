import TenMoves

/-! Canonicalize the two small-pair-pool kernels. Rank the five block labels
by their extra multiplicity and the five extra points by their block's rank;
ties are resolved by the original labels. -/
namespace TenKernelChart
open TenMoves Finset
set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

def indexBy (w : I → Nat) (i : I) : I :=
  ⟨(univ.filter (fun j : I => 5*w j+j.val < 5*w i+i.val)).card % 5, Nat.mod_lt _ (by decide)⟩

def blockMap (t : I → I) := indexBy (fun i => (univ.filter (fun j => t j=i)).card)
def slotMap (t : I → I) := indexBy (fun j => (blockMap t (t j)).val)
def weight (t : I → I) := ∑ i, (CernyFiberLift.fiber (extend t) i).card.choose 2

def chartOK (t : I → I) : Prop :=
  7≤weight t ∨
    (Function.Injective (blockMap t) ∧ Function.Injective (slotMap t) ∧
      ((∀ i, blockMap t (t i)=doubles (slotMap t i)) ∨ (∀ i, blockMap t (t i)=uneven (slotMap t i))))

private theorem local00 : ∀ a b c : I, chartOK ![0,0,a,b,c] := by
  unfold chartOK
  decide
private theorem local01 : ∀ a b c : I, chartOK ![0,1,a,b,c] := by
  unfold chartOK
  decide
private theorem local02 : ∀ a b c : I, chartOK ![0,2,a,b,c] := by
  unfold chartOK
  decide
private theorem local03 : ∀ a b c : I, chartOK ![0,3,a,b,c] := by
  unfold chartOK
  decide
private theorem local04 : ∀ a b c : I, chartOK ![0,4,a,b,c] := by
  unfold chartOK
  decide
private theorem local10 : ∀ a b c : I, chartOK ![1,0,a,b,c] := by
  unfold chartOK
  decide
private theorem local11 : ∀ a b c : I, chartOK ![1,1,a,b,c] := by
  unfold chartOK
  decide
private theorem local12 : ∀ a b c : I, chartOK ![1,2,a,b,c] := by
  unfold chartOK
  decide
private theorem local13 : ∀ a b c : I, chartOK ![1,3,a,b,c] := by
  unfold chartOK
  decide
private theorem local14 : ∀ a b c : I, chartOK ![1,4,a,b,c] := by
  unfold chartOK
  decide
private theorem local20 : ∀ a b c : I, chartOK ![2,0,a,b,c] := by
  unfold chartOK
  decide
private theorem local21 : ∀ a b c : I, chartOK ![2,1,a,b,c] := by
  unfold chartOK
  decide
private theorem local22 : ∀ a b c : I, chartOK ![2,2,a,b,c] := by
  unfold chartOK
  decide
private theorem local23 : ∀ a b c : I, chartOK ![2,3,a,b,c] := by
  unfold chartOK
  decide
private theorem local24 : ∀ a b c : I, chartOK ![2,4,a,b,c] := by
  unfold chartOK
  decide
private theorem local30 : ∀ a b c : I, chartOK ![3,0,a,b,c] := by
  unfold chartOK
  decide
private theorem local31 : ∀ a b c : I, chartOK ![3,1,a,b,c] := by
  unfold chartOK
  decide
private theorem local32 : ∀ a b c : I, chartOK ![3,2,a,b,c] := by
  unfold chartOK
  decide
private theorem local33 : ∀ a b c : I, chartOK ![3,3,a,b,c] := by
  unfold chartOK
  decide
private theorem local34 : ∀ a b c : I, chartOK ![3,4,a,b,c] := by
  unfold chartOK
  decide
private theorem local40 : ∀ a b c : I, chartOK ![4,0,a,b,c] := by
  unfold chartOK
  decide
private theorem local41 : ∀ a b c : I, chartOK ![4,1,a,b,c] := by
  unfold chartOK
  decide
private theorem local42 : ∀ a b c : I, chartOK ![4,2,a,b,c] := by
  unfold chartOK
  decide
private theorem local43 : ∀ a b c : I, chartOK ![4,3,a,b,c] := by
  unfold chartOK
  decide
private theorem local44 : ∀ a b c : I, chartOK ![4,4,a,b,c] := by
  unfold chartOK
  decide
theorem certified (t : I → I) : chartOK t := by
  have expand : t = ![t 0,t 1,t 2,t 3,t 4] := by funext i; fin_cases i <;> rfl
  rw [expand]
  generalize t 0 = i
  generalize t 1 = j
  fin_cases i <;> fin_cases j
  · exact local00 _ _ _
  · exact local01 _ _ _
  · exact local02 _ _ _
  · exact local03 _ _ _
  · exact local04 _ _ _
  · exact local10 _ _ _
  · exact local11 _ _ _
  · exact local12 _ _ _
  · exact local13 _ _ _
  · exact local14 _ _ _
  · exact local20 _ _ _
  · exact local21 _ _ _
  · exact local22 _ _ _
  · exact local23 _ _ _
  · exact local24 _ _ _
  · exact local30 _ _ _
  · exact local31 _ _ _
  · exact local32 _ _ _
  · exact local33 _ _ _
  · exact local34 _ _ _
  · exact local40 _ _ _
  · exact local41 _ _ _
  · exact local42 _ _ _
  · exact local43 _ _ _
  · exact local44 _ _ _
#print axioms certified
theorem shape_or_large (t : I → I) :
    7≤weight t ∨ ∃ (L R : Equiv.Perm I) (c : I → I), (c=doubles ∨ c=uneven) ∧
      ∀ i, L (t i)=c (R i) := by
  rcases certified t with large|⟨l,r,shape⟩
  · exact Or.inl large
  right
  let L := Equiv.ofBijective (blockMap t) (Finite.injective_iff_bijective.mp l)
  let R := Equiv.ofBijective (slotMap t) (Finite.injective_iff_bijective.mp r)
  rcases shape with h|h
  · exact ⟨L,R,doubles,Or.inl rfl,h⟩
  · exact ⟨L,R,uneven,Or.inr rfl,h⟩

#print axioms shape_or_large
end TenKernelChart
