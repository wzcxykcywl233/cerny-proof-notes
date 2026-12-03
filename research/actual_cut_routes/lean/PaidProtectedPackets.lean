import PaidPartition
import BlockMenuCutoff

/-! A seeded paid clique is spread to all block positions. The resulting
large physical packets remain coherent under the old menu after one
data-independent budget increment. -/
namespace PaidProtectedPackets
open Finset SaturatedRows CoarsePaid PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget PaidBlockWalk
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable [Fintype Q] [DecidableEq Q] (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem spread (onto : Function.Surjective E) (inj : Function.Injective e)
    (J h : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v) (pos : 0<h)
    (coh : coherent M e c E (J+1) h) (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀a : Window A (J+1),Function.Injective (ret M e c a.val))
    (L : ℕ) (old : ∀b : C,clique M e L (block E b)) (x : C) (T : Finset I)
    (inside : block E x ⊆ T) (cert : clique M e L T) :
    let U:=L+(Fintype.card C-1)*(v.length+1)+(Fintype.card Q-Fintype.card I)/h
    ∀i,∃D : Finset I,T.card≤D.card ∧ i∈D ∧ clique M e U D := by
  intro U i
  obtain ⟨D,big,covered,paid⟩:=priced M e c E onto inj J h v decoder pos coh conn perms L old x (E i) T inside cert
  exact ⟨D,big,covered (by simp),paid⟩

theorem protect (B h U : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v)
    (perms : ∀u : Window A B,Function.Injective (ret M e c u.val))
    (packets : ∀i,∃ D : Finset I,h≤D.card ∧ i∈D ∧ clique M e U D)
    (V : ℕ) (room : U+(B+v.length)≤V) :
    coherent M e c (PaidPartition.label M e V) B h := by
  intro i
  obtain ⟨D,large,home,paid⟩:=packets i
  refine ⟨D,large,?_⟩
  intro k member
  have same : PaidPartition.paidRel M e U k i:=⟨paid _ member _ home,paid _ home _ member⟩
  refine ⟨Quotient.sound (PaidPartition.expandBudget M e (by omega : U≤V) same),?_⟩
  intro a
  have real (j : I) : M.evalFrom (e j) (a.val++v)=e (ret M e c a.val j) := by
    rw [DFA.evalFrom_of_append,←decoder];rfl
  have actual:=PaidPartition.translated M e (A0:=B+v.length) same (a.val++v)
    (by simpa using Nat.add_le_add_right a.property v.length) (ret M e c a.val) (perms a) real
  exact Quotient.sound (PaidPartition.expandBudget M e room actual)

theorem oldBlocks (L V : ℕ) (room : L≤V) (old : ∀b : C,clique M e L (block E b)) (i j : I)
    (same : E i=E j) : PaidPartition.label M e V i=PaidPartition.label M e V j := by
  have one : i∈block E (E i):=by simp
  have two : j∈block E (E i):=by simp [same]
  exact Quotient.sound (PaidPartition.expandBudget M e room
    ⟨old _ i one j two,old _ j two i one⟩)

theorem coarsen {C' : Type*} [Fintype C'] [DecidableEq C'] (F : I → C') (ontoE : Function.Surjective E) (ontoF : Function.Surjective F)
    (extendsOld : ∀i j,E i=E j → F i=F j) (B : ℕ)
    (connectedOld : ∀x y,name M e c E B x=name M e c E B y) :
    ∀x y,name M e c F B x=name M e c F B y := by
  classical
  let project (x : C):=F (Function.surjInv ontoE x)
  have point (i : I) : project (E i)=F i:=extendsOld _ _ (Function.rightInverse_surjInv ontoE (E i))
  have lift (x y : C) : Relation.EqvGen (link M e c E B) x y →
      name M e c F B (project x)=name M e c F B (project y) := by
    intro path
    induction path with
    | rel p q arc =>
      obtain ⟨u,i,rfl,rfl⟩:=arc
      rw [point,point]
      exact (stable M e c F B u i).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  intro x y
  obtain ⟨i,rfl⟩:=ontoF x
  obtain ⟨j,rfl⟩:=ontoF y
  have eq:=lift _ _ (Quotient.exact (connectedOld (E i) (E j)))
  simpa only [point] using eq

#print axioms spread
#print axioms protect
#print axioms oldBlocks
#print axioms coarsen
end PaidProtectedPackets
