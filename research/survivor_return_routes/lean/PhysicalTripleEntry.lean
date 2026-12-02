import RegularMatchProjection
import TripleMergeTools
import AdaptiveSixRoute

/-! A physical word of length at most n-1 moves any independent triple of a
positive regular six-point orbit graph to a true rank drop or to an actual
triple containing an orbit edge. -/
namespace PhysicalTripleEntry
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem enter {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (E : Family) (d : ℕ) (pos : 0<d)
    (reg : ∀ x,(nb E x).card=d) (T : Edge) (tr : T.card=3) (free : Indep E T) :
    ∃ (w : List α) (W : Edge),w.length≤Fintype.card Q-1 ∧ W.card≤3 ∧
      Lands M e T w W ∧ (W.card≤2 ∨ ∃ U∈E,U⊆W) := by
  classical
  obtain ⟨block,bon,only⟩ := RegularMatchProjection.color E T tr free d pos reg
  let er (t : T) := e t.val
  let cr (q : Q) := block (c q)
  have sr : Function.Surjective cr := bon.comp onto
  have nt : Fintype.card T=3 := (Fintype.card_coe _).trans tr
  have enough : 3≤Fintype.card Q := by
    have := Fintype.card_le_of_surjective _ sr
    omega
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs cr sr er (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩ := bad
  let row (k : I) := c (M.evalFrom (e k) v)
  let W := T.image row
  have act (k : I) : M.evalFrom (e k) (v++[a])=e (row k) := by simpa [row,DFA.evalFrom_of_append] using entry (M.evalFrom (e k) v)
  have land : Lands M e T (v++[a]) W := fun k hk => ⟨row k,mem_image_of_mem _ hk,act k⟩
  have tw : W.card≤3 := card_image_le.trans tr.le
  refine ⟨v++[a],W,by simp;omega,tw,land,?_⟩
  have valne : i.val≠j.val := fun eq => diff (Subtype.ext eq)
  rcases only (row i.val) (row j.val) same with eq|edge
  · exact Or.inl (loses row T tr.le i.val j.val i.property j.property valne eq)
  · refine Or.inr ⟨{row i.val,row j.val},edge.2,?_⟩
    exact insert_subset_iff.mpr ⟨mem_image_of_mem _ i.property,singleton_subset_iff.mpr (mem_image_of_mem _ j.property)⟩

#print axioms enter
end PhysicalTripleEntry
