import Mathlib

/-! Colour the hard pairs on any four labels after every triple has an easy pair. -/
namespace FourPalette
def edge (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i=j then true else
  let lo := min i.val j.val
  let hi := max i.val j.val
  b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
     else if lo=1 then (if hi=2 then 3 else 4) else 5)
def noTri (b : Fin 6 → Bool) : Prop :=
  ∀ i j k : Fin 4,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true
def covers (b : Fin 6 → Bool) (p : Fin 4 → Fin 2) : Prop :=
  ∀ i j,p i=p j → edge b i j=true

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem paint (b : Fin 6→Bool) (h : noTri b) : ∃ p : Fin 4→Fin 2,covers b p := by
  revert b
  unfold noTri covers
  decide +kernel
#print axioms paint
end FourPalette
