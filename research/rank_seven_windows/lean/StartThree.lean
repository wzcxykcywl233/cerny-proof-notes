import FirstGate
import NineTenLate

/-! A common price for three drops and the next collision, uniform
in the rank. Both branches give a single usable prefix. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem startThree (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (r : ℕ) (lo : 6≤r)
    (rank : (univ.image (fun q => M.step q a)).card=r) :
    ∃ (z : List α) (B : ℕ),
      (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      2*z.length≤9*(Fintype.card Q-r)+44 ∧
      PairIn M (r-3) B ∧ 2*B≤7*(Fintype.card Q-r)+34 := by
  have ge : r≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨e,c,_,_,entry,v,hi,bad,perm,rv⟩ := first M hs a r (by omega) rank
  by_cases late : (Fintype.card Q-r)/2+1<v.length
  · obtain ⟨K,L,_,_,z,phys,window,_,_,_,_,_,zl,rz,p⟩ :=
      threeStops M hs reach r lo a e c entry v bad perm hi late
    refine ⟨z,_,rz,?_,p,?_⟩
    · unfold toll at zl
      omega
    · unfold toll
      omega
  let x := a::(v++[a])
  have xl : x.length=v.length+2 := by simp [x]
  have p₁ := start M hs x (r-1) (by omega) (by omega) rv
  have lift₁ {B : ℕ} (h : PairIn M (r-1) B) : PairIn M (r-2+1) B := by rw [show r-2+1=r-1 by omega];exact h
  have lift₂ {B : ℕ} (h : PairIn M (r-2) B) : PairIn M (r-3+1) B := by rw [show r-3+1=r-2 by omega];exact h
  have p₂ := reuse M hs [a] (r-2) r (r-3) (by omega) (by omega)
    (by omega) (by omega) (by omega) rank.le _ (lift₁ p₁)
  have p₃ := reuse M hs [a] (r-3) r (r-5) (by omega) (by omega)
    (by omega) (by omega) (by omega) rank.le _ (lift₂ p₂)
  obtain ⟨u,ul,ru⟩ := drop M _ _ p₁ _ rv
  rw [Nat.sub_sub] at ru
  obtain ⟨w,wl,rw'⟩ := drop M _ _ p₂ _ ru
  refine ⟨x++u++w,_,?_,?_,p₃,?_⟩
  · simpa only [x,image_image,Function.comp_def,DFA.evalFrom_of_append,Nat.sub_sub] using rw'
  · simp only [List.length_append]
    simp only [List.length_singleton] at wl
    omega
  · simp only [List.length_singleton]
    omega

#print axioms startThree
end LongReturns.OrbitWindow
