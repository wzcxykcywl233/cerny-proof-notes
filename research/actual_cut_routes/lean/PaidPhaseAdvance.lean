import PaidProtectedPackets

/-! A whole paid-block expansion phase, conditional only on its starting
large clique. The next paid relation is a canonical raw-word budget. -/
namespace PaidPhaseAdvance
open Finset SaturatedRows CoarsePaid PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget PaidBlockWalk
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty I]
variable [Fintype Q] [DecidableEq Q] (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem countBound (U : ℕ) (onto : Function.Surjective E)
    (inside : ∀i j,E i=E j → PaidPartition.label M e U i=PaidPartition.label M e U j) :
    PaidPartition.count M e U ≤ Fintype.card C := by
  let f (x : C):=PaidPartition.label M e U (Function.surjInv onto x)
  have all : Function.Surjective f := by
    intro k
    obtain ⟨i,rfl⟩:=Quotient.mk_surjective k
    exact ⟨E i,inside _ _ (Function.rightInverse_surjInv onto (E i))⟩
  simpa [PaidPartition.count] using Nat.card_le_card_of_surjective _ all

theorem canonical (V : ℕ) [DecidableEq (PaidPartition.Class M e V)] (x : PaidPartition.Class M e V) :
    clique M e V (block (PaidPartition.label M e V) x) := by
  classical
  let _ : Fintype (PaidPartition.Class M e V):=Fintype.ofFinite _
  intro i hi k hk
  have same : PaidPartition.label M e V i=PaidPartition.label M e V k :=
    ((mem_block _ _ _).mp hi).trans ((mem_block _ _ _).mp hk).symm
  exact (show PaidPartition.paidRel M e V i k from Quotient.exact same).1

theorem phase (onto : Function.Surjective E) (inj : Function.Injective e)
    (J h : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v) (pos : 0<h)
    (coh : coherent M e c E (J+1) h) (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀a : Window A (J+1),Function.Injective (ret M e c a.val))
    (L : ℕ) (old : ∀b : C,clique M e L (block E b)) (x : C) (T : Finset I) (nonempty : 0<T.card)
    (inside : block E x ⊆ T) (cert : clique M e L T) :
    let a:=Fintype.card C
    let ex:=Fintype.card Q-Fintype.card I
    let U:=L+(a-1)*(v.length+1)+ex/h
    let W:=U+(J+1+v.length)
    let B:=min (J+1) (ex/(2*T.card)+1)
    ∃V,W≤V ∧ V≤W+(a-1)*(v.length+1) ∧
      (∀i j,E i=E j → PaidPartition.label M e V i=PaidPartition.label M e V j) ∧
      (∀u : Window A 1,∀i j,PaidPartition.label M e V i=PaidPartition.label M e V j →
        PaidPartition.label M e V (ret M e c u.val i)=PaidPartition.label M e V (ret M e c u.val j)) ∧
      coherent M e c (PaidPartition.label M e V) (J+1) T.card ∧
      (∀b d,name M e c (PaidPartition.label M e V) B b=name M e c (PaidPartition.label M e V) B d) := by
  classical
  intro a ex U W B
  have cover:=PaidProtectedPackets.spread M e c E onto inj J h v decoder pos coh conn perms L old x T inside cert
  have low : L≤W:=(Nat.le_add_right L _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have counts:=countBound M e E W onto (PaidProtectedPackets.oldBlocks M e E L W low old)
  let g (u : Window A 1):=ret M e c u.val
  let word (u : Window A 1):=u.val++v
  have cheap (u : Window A 1) : (word u).length≤v.length+1:=by
    have bound:=u.property;simp [word];omega
  have perm (u : Window A 1): Function.Injective (g u) := perms (PhysicalOrbitPrice.up (by omega) u)
  have real (u : Window A 1) (i : I):M.evalFrom (e i) (word u)=e (g u i) := by
    rw [DFA.evalFrom_of_append,←decoder];rfl
  obtain ⟨n,levels,closed⟩:=PaidPartition.closes M e g word W (v.length+1) cheap perm real
  let V:=W+n*(v.length+1)
  have room : W≤V:=by dsimp [V];omega
  have available : n≤a-1:=by change _≤Fintype.card C-1;omega
  refine ⟨V,room,Nat.add_le_add_left (Nat.mul_le_mul_right _ available) W,?_⟩
  have oldNew:=PaidProtectedPackets.oldBlocks M e E L V (low.trans room) old
  have thick:=PaidProtectedPackets.protect M e c (J+1) T.card U v decoder perms cover V room
  have ontoNew : Function.Surjective (PaidPartition.label M e V):=Quotient.mk_surjective
  have full:=PaidProtectedPackets.coarsen M e c E (PaidPartition.label M e V) onto ontoNew oldNew (J+1) conn
  refine ⟨oldNew,?_,thick,?_⟩
  · intro u i j eq;exact Quotient.sound (closed u i j (Quotient.exact eq))
  · exact BlockMenuCutoff.capped M e c (PaidPartition.label M e V) ontoNew inj (J+1) T.card nonempty thick full perms

#print axioms phase
end PaidPhaseAdvance
