import PhysicalCut
import BoundaryOutput

/-! Handle a fixed missing label at the small block of a first singular row. -/
namespace SignedSingleton
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s : I → I) (S : Witness s) (A F : ℕ) (sr : Row M e s F) (mK : S.missed∈S.ker)
    (non : (univ.erase S.missed).Nonempty) (nav : Nav M e (univ.erase S.missed) A) :
    Result M t.length (Fintype.card I) A F (Fintype.card Q-(Fintype.card I-1)+t.length) := by
  classical
  let m := S.missed
  let D := univ.erase m
  have dc : D.card=Fintype.card I-1 := by simp [D]
  have dp : D≠univ := by intro eq;have h : m∈D := eq ▸ mem_univ _;exact notMem_erase _ _ h
  obtain ⟨w,wl,a,ha,exit⟩ := PhysicalCut.outside M reach e c ei onto D non dp
  let z := row M e c w
  have za : z a=m := by by_contra ne;exact exit (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have zr := PhysicalCut.castRow M e c t entry w (Fintype.card Q-D.card) wl
  obtain ⟨x,y,xy,ker⟩ := card_eq_two.mp S.size
  have pick : ∃ y∈S.ker,y≠m := by
    by_cases eq : x=m
    · exact ⟨y,by simp [ker],eq ▸ xy.symm⟩
    · exact ⟨x,by simp [ker],eq⟩
  obtain ⟨y,yk,ym⟩ := pick
  have miss (x : I) : s x≠m := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [S.range] at mem;exact (mem_erase.mp mem).1
  obtain ⟨g,rg,one⟩ := SinglePointPool.reset M e m y a s z A (Fintype.card Q-D.card+t.length) F sr zr ym (mem_erase.mp ha).1
    (S.same _ mK _ yk) miss za nav
  obtain ⟨v,sync,b⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg D (S.range.le) one
  refine Or.inr ⟨v,sync,Or.inl ?_⟩
  change v.length≤t.length+F+RouteIteration.bank (SinglePointPool.price D.card A (Fintype.card Q-D.card+t.length) F) D.card at b
  simpa only [dc] using b

#print axioms resolve
end SignedSingleton
