import SaturatedLayers
import SaturatedEdge

/-! A single physically reachable transversal triggers every active
original letter. Each resulting gate is an oriented one-unit defect,
and the same unordered endpoint pair captures *every* fibre conflict
of that original letter, even away from the selected transversal. -/
namespace SaturatedPhysical
open Finset Module SaturatedRows SaturatedLayers SaturatedPencil SaturatedEdge
variable {Q I α : Type*} [Fintype Q] [Fintype I] [DecidableEq I]

def active (M : DFA α Q) (c : Q → I) (a : α) := ¬(push c).ker≤(test M c a).ker

def Confines (c p : Q → I) (i j : I) := ∀ q z : Q,c q=c z → p q≠p z →
    (p q=i ∨ p q=j) ∧ (p z=i ∨ p z=j)

theorem swap {c p : Q → I} {i j : I} (h : Confines c p i j) : Confines c p j i :=
  fun x y eq ne => ⟨(h x y eq ne).1.symm,(h x y eq ne).2.symm⟩

theorem passive (M : DFA α Q) (c : Q → I) (a : α) (off : ¬active M c a) (q z : Q) (same : c q=c z) :
    c (M.step q a)=c (M.step z a) := by
  classical
  have inclusion : (push c).ker≤(test M c a).ker := Classical.not_not.mp off
  have zero := inclusion (pair_mem c same)
  change push (fun x => c (M.step x a)) (atom q-atom z)=0 at zero
  rw [map_sub,push_atom,push_atom] at zero
  by_contra ne;exact different ne zero

theorem commonEdge (M : DFA α Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List α,¬Function.Injective (ret M e c w)) :
    ∃ u : List α,u.length=d ∧ Function.Bijective (ret M e c u) ∧
      ∀ a : α,active M c a → ∃ miss dup : I,
        Direction (ret M e c (u++[a])) miss dup ∧ Confines c (fun q => c (M.step q a)) miss dup := by
  obtain ⟨u,ul,_,choose⟩:=common M e c onto d dp dim short late
  obtain ⟨complete,counts⟩:=full M e c onto d dim short late
  have gap : finrank ℚ (level M e (d-1))+1=finrank ℚ (push c).ker := by
    rw [counts _ (Nat.sub_le _ _),ker_size c onto,←dim];omega
  have inK : diff M e u∈(push c).ker := complete.le (gen M e u ul.le)
  refine ⟨u,ul,(Finite.injective_iff_bijective).mp (short u ul.le),?_⟩
  intro a on
  obtain ⟨hyper,read⟩:=choose a on
  let f : Q → I:=fun q => c (M.step q a)
  obtain ⟨i,j,ne,all,capt⟩:=paired c f onto _ hyper gap on
  obtain ⟨t,eq⟩:=all _ inK
  have tn : t≠0 := by intro zero;apply read;rw [zero,zero_smul] at eq;exact eq
  have comp : ret M e f u=ret M e c (u++[a]) := by funext i;simp [ret,row,f,DFA.evalFrom_of_append]
  have first : f ∘ e=ret M e c [a] := rfl
  rw [projected,comp,first,bij (short [a] (by simp;omega))] at eq
  rcases orient _ i j ne t tn eq with direct|opposite
  · exact ⟨i,j,direct,capt⟩
  · exact ⟨j,i,opposite,swap capt⟩

#print axioms commonEdge
end SaturatedPhysical
