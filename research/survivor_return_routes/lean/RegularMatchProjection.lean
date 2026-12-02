import IndependentTriple
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A regular six-point orbit graph with an independent triple supplies three
physical colors.  A collision of colors is either a true equality or an edge
of the full orbit graph.  The matching need not be fixed by the return menu. -/
namespace RegularMatchProjection
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges

theorem color (E : Family) (T : Edge) (tr : T.card=3) (free : Indep E T)
    (d : ℕ) (pos : 0<d) (reg : ∀ x,(nb E x).card=d) :
    ∃ block : I → T, Function.Surjective block ∧ ∀ x y,block x=block y → x=y ∨ Adj E x y := by
  classical
  let nbr (i : T) := nb E i.val
  have hall (s : Finset T) : s.card≤(s.biUnion nbr).card := by
    let X : Edge := s.image Subtype.val
    let U : Edge := s.biUnion nbr
    have each (x : I) (hx : x∈X) : U.bipartiteAbove (Adj E) x=nb E x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      ext y
      rw [mem_bipartiteAbove,mem_nb,and_iff_right_iff_imp]
      exact fun e => mem_biUnion.mpr ⟨i,hi,(mem_nb _ _ _).mpr e⟩
    have some (y : I) : X.bipartiteBelow (Adj E) y⊆nb E y := by
      intro x hx
      exact (mem_nb _ _ _).mpr (RegularSixEdges.symm.mp (mem_filter.mp hx).2)
    have counted := Finset.card_mul_le_card_mul (Adj E) (s:=X) (t:=U) (m:=d) (n:=d)
      (fun x hx => (by rw [each x hx,reg] : d≤_)) (fun y _ => (card_le_card (some y)).trans (reg y).le)
    have bound := Nat.le_of_mul_le_mul_right counted pos
    simpa [X,U,card_image_of_injective _ Subtype.val_injective] using bound
  obtain ⟨f,inj,nf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have adjacent (i : T) : Adj E i.val (f i) := (mem_nb _ _ _).mp (nf i)
  have outside (i : T) : f i∈Tᶜ := mem_compl.mpr ((opposing E d reg T tr free _ _ (adjacent i)).mp i.property)
  let g (i : T) : ↥Tᶜ := ⟨f i,outside i⟩
  have gi : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
  have counts : Fintype.card T=Fintype.card ↥Tᶜ := by rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,tr]
  let e : T ≃ ↥Tᶜ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨gi,counts⟩)
  let block (x : I) : T := if hx : x∈T then ⟨x,hx⟩ else e.symm ⟨x,mem_compl.mpr hx⟩
  refine ⟨block,fun i => ⟨i.val,by simp [block,i.property]⟩,?_⟩
  have matchEdge (y : ↥Tᶜ) : Adj E (e.symm y).val y.val := by
    have hh : f (e.symm y)=y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact hh ▸ adjacent (e.symm y)
  intro x y h
  by_cases hx : x∈T <;> by_cases hy : y∈T <;> simp [block,hx,hy] at h
  · exact Or.inl h
  · have eq : x=(e.symm ⟨y,mem_compl.mpr hy⟩).val := congrArg Subtype.val h
    exact Or.inr (eq ▸ matchEdge ⟨y,mem_compl.mpr hy⟩)
  · have eq : (e.symm ⟨x,mem_compl.mpr hx⟩).val=y := congrArg Subtype.val h
    exact Or.inr (eq ▸ RegularSixEdges.symm.mp (matchEdge ⟨x,mem_compl.mpr hx⟩))
  · exact Or.inl h

#print axioms color
end RegularMatchProjection
