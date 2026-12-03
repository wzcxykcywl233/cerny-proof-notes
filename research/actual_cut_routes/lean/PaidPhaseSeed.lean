import PaidPhaseAdvance
import DirectedComponents

/-! A split or a nonloop paid root leaving each old block supplies the
large starting seed for the verified phase-advance theorem. -/
namespace PaidPhaseSeed
open Finset SaturatedRows CoarsePaid PaidBlockWalk PaidPartition
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (E : I → C)

def network (U : ℕ) : DirectedComponents.Network I where
  path:=roots M e U
  refl i:=by simp [roots,Paid.zero]
  trans p q:=by simpa only [roots,sub_add_sub_cancel] using Paid.add p q

theorem glue (U h : ℕ) (old : ∀x : C,clique M e U (block E x))
    (thick : ∀x : C,h≤(block E x).card) (i k : I) (cross : E i≠E k) (pair : paidRel M e U i k) :
    ∃ (x : C) (T : Finset I),2*h≤T.card ∧ block E x⊆T ∧ clique M e U T := by
  let X:=block E (E i)
  let Y:=block E (E k)
  have disj : Disjoint X Y :=by
    apply disjoint_left.mpr
    intro p hp hq
    exact cross (((mem_block _ _ _).mp hp).symm.trans ((mem_block _ _ _).mp hq))
  have sz : (X∪Y).card=X.card+Y.card:=card_union_of_disjoint disj
  have first:=thick (E i);have last:=thick (E k)
  change h≤X.card at first;change h≤Y.card at last
  refine ⟨E i,X∪Y,by omega,subset_union_left,?_⟩
  have eq (b : I) (hb : b∈X∪Y) : label M e U b=label M e U i := by
    rcases mem_union.mp hb with p | q
    · exact Quotient.sound (show paidRel M e U b i from ⟨old _ b p i (by simp),old _ i (by simp) b p⟩)
    · have same : label M e U b=label M e U k :=Quotient.sound
          (show paidRel M e U b k from ⟨old _ b q k (by simp),old _ k (by simp) b q⟩)
      exact same.trans ((Quotient.sound pair : label M e U i=label M e U k).symm)
  intro p hp q hq
  exact (show paidRel M e U p q from Quotient.exact ((eq p hp).trans (eq q hq).symm)).1

theorem outgoing [Nonempty I] (U h : ℕ) (old : ∀x : C,clique M e U (block E x))
    (thick : ∀x : C,h≤(block E x).card)
    (escape : ∀x : C,∃i j,E i=x ∧ E j≠x ∧ roots M e U i j) :
    ∃ (x : C) (T : Finset I),2*h≤T.card ∧ block E x⊆T ∧ clique M e U T := by
  classical
  obtain ⟨p,_,sink⟩:=DirectedComponents.terminal (network M e U) (Classical.choice (inferInstance : Nonempty I))
  obtain ⟨i,j,ei,ej,out⟩:=escape (E p)
  have first : roots M e U p i:=old (E p) p (by simp) i ((mem_block _ _ _).mpr ei)
  have go : roots M e U p j:=(network M e U).trans first out
  exact glue M e E U h old thick p j (Ne.symm ej) ⟨go,sink j go⟩

theorem split (L h : ℕ) (old : ∀x : C,clique M e L (block E x))
    (thick : ∀x : C,h≤(block E x).card) (z : List A) (g : I → I) (perm : Function.Injective g)
    (real : ∀i,M.evalFrom (e i) z=e (g i)) (i k : I) (same : E i=E k) (apart : E (g i)≠E (g k)) :
    ∃ (x : C) (T : Finset I),2*h≤T.card ∧ block E x⊆T ∧ clique M e (L+z.length) T := by
  have p : i∈block E (E i):=by simp
  have q : k∈block E (E i):=by simp [same]
  have together : paidRel M e L i k:=⟨old _ i p k q,old _ k q i p⟩
  apply glue M e E (L+z.length) h (fun b => increase M e (Nat.le_add_right _ _) (old b)) thick _ _ apart
  exact translated M e together z le_rfl g perm real

#print axioms glue
#print axioms outgoing
#print axioms split
end PaidPhaseSeed
