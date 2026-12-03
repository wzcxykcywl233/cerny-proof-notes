import PhysicalMooreTypes
import SignedProbeMask
import ChooseProbes

namespace MooreTernaryCard
open Finset Module SaturatedRows MooreUnit MoorePhysical PhysicalOrbitPrice PhysicalMooreTypes
open scoped Classical
variable {A Q I B : Type*} [Fintype Q] [Fintype I] [Fintype B]
variable (M : DFA A Q) (col : Q → B) (e : I → Q)
theorem count (onto : Function.Surjective (col ∘ e)) (j : ℕ)
    (acts : ∀u : Window A j,∃p : Equiv.Perm B,∀i,ret M e col u.val i=p (col (e i))) :
    Nat.card (Pt M col j)-Fintype.card B ≤ 3^(finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j))-1 :=by
  obtain ⟨sig,key,base,out,root,ident⟩:=representatives M col e onto j acts
  have bound:=types M col j sig key base out root ident
  let T:=(univ.image sig).erase 0
  let coord (i : Window A j × B) : V M col j →ₗ[ℚ] ℚ:=(Finsupp.lapply i.2).comp (test M col j i.1)
  have separates : ∀x y : V M col j,(∀i,coord i x=coord i y) → x=y:=by
    intro x y h;exact PhysicalMooreTypes.separates M col j x y (fun u => Finsupp.ext (fun b => h (u,b)))
  have cloud:=ChooseProbes.ternary_nonzero coord separates T (by simp [T]) (by
    intro x hx i
    obtain ⟨z,_,rfl⟩:=mem_image.mp (mem_erase.mp hx).2
    change (test M col j i.1 (sig z)) i.2 = -1 ∨ (test M col j i.1 (sig z)) i.2=0 ∨ (test M col j i.1 (sig z)) i.2=1
    rw [root]
    rcases SignedProbeMask.signs (out z i.1) (base i.1 (key z)) i.2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h)
  rw [dimension] at cloud
  change Nat.card (Pt M col j) ≤ Fintype.card B+T.card at bound
  omega

#print axioms count
end MooreTernaryCard
