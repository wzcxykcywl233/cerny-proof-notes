import Mathlib
/-! The classical five-cycle example simultaneously forces twelve rotations and
four singular letters in any reset word. -/
namespace FivePointSharp
def action (b : Bool) (i : Fin 5) : Fin 5 := if b then (if i=4 then 0 else i) else i+1
def code (T : Finset (Fin 5)) : Nat := ∑ i ∈ T, 2^i.val
def rotTable : List Nat := [0, 0, 0, 4, 0, 8, 3, 8, 0, 5, 7, 9, 2, 10, 7, 12, 0, 0, 4, 4, 6, 8, 8, 8, 1, 5, 9, 9, 6, 10, 11, 12]
def foldTable : List Nat := [0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 3, 1, 3, 2, 3, 0, 1, 2, 2, 2, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 4]
def pot (b : Bool) (T : Finset (Fin 5)) := (if b then foldTable else rotTable)[code T]!
theorem edge (t b : Bool) (T : Finset (Fin 5)) :
    pot t T ≤ pot t (T.image (action b)) + (if t=b then 1 else 0) := by
  revert t b T; decide
def run (T : Finset (Fin 5)) (w : List Bool) := w.foldl (fun S b => S.image (action b)) T
theorem pay (t : Bool) (T : Finset (Fin 5)) (w : List Bool) :
    pot t T ≤ pot t (run T w) + w.count t := by
  induction w generalizing T with
  | nil => simp [run]
  | cons a w ih =>
    have e := edge t a T
    have h := ih (T.image (action a))
    simp only [run,List.foldl_cons,List.count_cons] at *
    cases t <;> cases a <;> simp at * <;> omega
theorem sharp_counts (w : List Bool) (h : (run Finset.univ w).card=1) :
    12 ≤ w.count false ∧ 4 ≤ w.count true := by
  have base : pot false Finset.univ=12 ∧ pot true Finset.univ=4 := by decide
  have z : ∀ T : Finset (Fin 5), T.card=1 → pot false T=0 ∧ pot true T=0 := by decide
  obtain ⟨za,zb⟩ := z _ h
  have a := pay false Finset.univ w
  have b := pay true Finset.univ w
  omega
def opt : List Bool := true :: List.flatten (List.replicate 3 [false,false,false,false,true])
theorem attained : (run Finset.univ opt).card=1 ∧ opt.count false=12 ∧ opt.count true=4 := by decide
theorem minimum_price (p f : Nat) :
    IsLeast {cost : Nat | ∃ w : List Bool, (run Finset.univ w).card=1 ∧
      cost = w.count false * p + w.count true * f} (12*p+4*f) := by
  refine ⟨⟨opt,attained.1,by simp [attained.2.1,attained.2.2]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (sharp_counts w hw).1)
    (Nat.mul_le_mul_right _ (sharp_counts w hw).2)
#print axioms minimum_price
end FivePointSharp
