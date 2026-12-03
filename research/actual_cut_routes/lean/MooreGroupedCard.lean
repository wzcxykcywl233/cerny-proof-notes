import RootedCloud
import PhysicalMooreTypes
namespace MooreGroupedCard
open Finset Module SaturatedRows MooreUnit MoorePhysical PhysicalOrbitPrice PhysicalMooreTypes
open scoped Classical
variable {A Q I B : Type*} [Fintype Q] [Fintype I] [Fintype B]
variable (M : DFA A Q) (col : Q → B) (e : I → Q)
theorem count (onto : Function.Surjective (col ∘ e)) (j : ℕ)
    (acts : ∀u : Window A j,∃p : Equiv.Perm B,∀i,ret M e col u.val i=p (col (e i))) :
    Nat.card (Pt M col j)-Fintype.card B ≤ 2*(2^(finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j))-1) :=by
  obtain ⟨sig,key,base,out,root,ident⟩:=representatives M col e onto j acts
  have bound:=types M col j sig key base out root ident
  let T:=(univ.image sig).erase 0
  have cloud:=RootedCloud.count _ (V M col j) le_rfl (test M col j) (separates M col j) base T
    (fun x hx => (mem_erase.mp hx).1) (by
      intro x hx;obtain ⟨z,_,rfl⟩:=mem_image.mp (mem_erase.mp hx).2
      exact ⟨key z,out z,root z⟩)
  rw [dimension] at cloud
  change Nat.card (Pt M col j) ≤ Fintype.card B+T.card at bound
  omega
#print axioms count
end MooreGroupedCard
