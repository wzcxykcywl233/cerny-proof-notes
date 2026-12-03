import PaidArrowLocator

/-! A formal complete doubling phase for arbitrary physical transition
tables, given a splitting real return or one paid oriented cross-block
root in an invariant menu. -/
namespace PaidDoubling
open Finset SaturatedRows CoarsePaid PaidBlockWalk PaidPartition PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty I]
variable [Fintype Q] [DecidableEq Q] (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem step (onto : Function.Surjective E) (inj : Function.Injective e)
    (J h : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v) (pos : 0<h)
    (coh : coherent M e c E (J+1) h) (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀a : Window A (J+1),Function.Injective (ret M e c a.val))
    (L F : ℕ) (old : ∀b : C,clique M e L (block E b))
    (source :
      (∃(z : List A) (g : I → I) (i k : I),z.length≤F ∧ Function.Injective g ∧
        (∀j,M.evalFrom (e j) z=e (g j)) ∧ E i=E k ∧ E (g i)≠E (g k)) ∨
      ((∀u : Window A (J+1),∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k)) ∧
       ∃ i k,E i≠E k ∧ roots M e (L+F) i k)) :
    let a:=Fintype.card C
    let ex:=Fintype.card Q-Fintype.card I
    let P:=(a-1)*(v.length+1)+ex/h
    let nextB:=min (J+1) (ex/(2*(2*h))+1)
    ∃V,L≤V ∧ V≤L+F+2*P+(J+1+v.length)+(a-1)*(v.length+1) ∧
      (∀i j,E i=E j → PaidPartition.label M e V i=PaidPartition.label M e V j) ∧
      (∀u : Window A 1,∀i j,PaidPartition.label M e V i=PaidPartition.label M e V j →
        PaidPartition.label M e V (ret M e c u.val i)=PaidPartition.label M e V (ret M e c u.val j)) ∧
      coherent M e c (PaidPartition.label M e V) (J+1) (2*h) ∧
      (∀b d,name M e c (PaidPartition.label M e V) nextB b=name M e c (PaidPartition.label M e V) nextB d) := by
  classical
  intro a ex P nextB
  have thick (b : C) : h≤(block E b).card:=by
    obtain ⟨i,rfl⟩:=onto b
    obtain ⟨D,sz,stays⟩:=coh i
    exact sz.trans (card_le_card (fun k hk => (mem_block _ _ _).mpr (stays k hk).1))
  let seed:=L+F+P
  have oldPrice : L ≤ seed:=(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have larger (b : C):=increase M e oldPrice (old b)
  have big : ∃ (b : C) (T : Finset I),2*h≤T.card ∧ block E b⊆T ∧ clique M e seed T := by
    rcases source with split | ⟨invar,i,k,cross,root⟩
    · obtain ⟨z,g,i,k,bound,perm,real,same,apart⟩:=split
      obtain ⟨b,T,sz,contains,paid⟩:=PaidPhaseSeed.split M e E L h old thick z g perm real i k same apart
      exact ⟨b,T,sz,contains,increase M e ((Nat.add_le_add_left bound L).trans (Nat.le_add_right _ _)) paid⟩
    · have arrows:=PaidArrowLocator.spread M e c E onto inj J h v decoder pos coh conn perms invar (L+F) i k cross root
      exact PaidPhaseSeed.outgoing M e E seed h larger thick arrows
  obtain ⟨b,T,double,contains,paid⟩:=big
  obtain ⟨V,room,price,coarse,stable,coherentT,connectedT⟩:=
    PaidPhaseAdvance.phase M e c E onto inj J h v decoder pos coh conn perms seed larger b T (by omega) contains paid
  have eq : seed+(a-1)*(v.length+1)+ex/h = seed+P := by dsimp [P];omega
  change seed+(a-1)*(v.length+1)+ex/h+(J+1+v.length)≤V at room
  change V≤ seed+(a-1)*(v.length+1)+ex/h+(J+1+v.length)+(a-1)*(v.length+1) at price
  rw [eq] at room price
  have Lsub : L≤V:=oldPrice.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans room))
  have enough : V≤L+F+2*P+(J+1+v.length)+(a-1)*(v.length+1):=by dsimp [seed] at price;omega
  have broad : coherent M e c (PaidPartition.label M e V) (J+1) (2*h) := by
    intro i;obtain ⟨D,sz,prot⟩:=coherentT i;exact ⟨D,double.trans sz,prot⟩
  refine ⟨V,Lsub,enough,coarse,stable,broad,?_⟩
  have oldConn:=PaidProtectedPackets.coarsen M e c E (PaidPartition.label M e V) onto
    (show Function.Surjective (PaidPartition.label M e V) from Quotient.mk_surjective) coarse (J+1) conn
  exact BlockMenuCutoff.capped M e c (PaidPartition.label M e V) Quotient.mk_surjective inj (J+1) (2*h) (by omega)
    broad oldConn perms

#print axioms step
end PaidDoubling
