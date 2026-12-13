import SplitLabels

/-! A standard eleven-cycle in cyclic coordinates. -/
namespace LongReturns.PrimeCycle

def Adj (i j : Fin 11) : Prop :=
  (i.val+1)%11=j.val ∨ (j.val+1)%11=i.val

theorem adj (i : Fin 11) : Adj i (i+1) := Or.inl rfl
#print axioms adj
end LongReturns.PrimeCycle
