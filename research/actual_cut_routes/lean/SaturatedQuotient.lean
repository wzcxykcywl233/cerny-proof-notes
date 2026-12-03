import SaturatedPhysical

/-! Weak connectivity of every group-closed hull of the actual defect
edges. Presented by the universal property of the component equivalence,
this works whether or not the cheap permutations act transitively. -/
namespace SaturatedQuotient
open SaturatedRows SaturatedLayers SaturatedPhysical SaturatedEdge
variable {Q I α : Type*} [Fintype Q] [Fintype I] [DecidableEq I]

theorem trivial (M : DFA α Q) (hs : M.IsSynchronizing) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (base : Function.Bijective (c ∘ e)) (rel : Setoid I)
    (zero : ∀ i j,rel.r (c (e i)) (c (e j)) ↔ rel.r i j)
    (each : ∀ a i j,rel.r (ret M e c [a] i) (ret M e c [a] j) ↔ rel.r i j)
    (colored : ∀ a : α,∀ q z : Q,c q=c z → rel.r (c (M.step q a)) (c (M.step z a))) :
    ∀ i j : I,rel.r i j := by
  have reflect (a : α) (q z : Q) (h : rel.r (c (M.step q a)) (c (M.step z a))) : rel.r (c q) (c z) := by
    obtain ⟨i,hi⟩:=base.2 (c q);obtain ⟨j,hj⟩:=base.2 (c z)
    have x:=colored a (e i) q hi
    have y:=colored a (e j) z hj
    have after : rel.r (ret M e c [a] i) (ret M e c [a] j) := rel.iseqv.trans (rel.iseqv.trans x h) (rel.iseqv.symm y)
    have before:=(zero i j).mpr ((each a i j).mp after)
    change c (e i)=c q at hi;change c (e j)=c z at hj
    rwa [hi,hj] at before
  have back (w : List α) : ∀ q z,rel.r (c (M.evalFrom q w)) (c (M.evalFrom z w)) → rel.r (c q) (c z) := by
    induction w with
    | nil => exact fun _ _ h => h
    | cons a w ih => exact fun q z h => reflect a q z (ih _ _ h)
  obtain ⟨w,s,all⟩:=hs
  intro i j;obtain ⟨q,rfl⟩:=onto i;obtain ⟨z,rfl⟩:=onto j
  apply back w q z;rw [all q,all z]

theorem weak (M : DFA α Q) (hs : M.IsSynchronizing) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (base : Function.Bijective (c ∘ e)) (miss dup : (a : α) → active M c a → I)
    (pins : ∀ a,∀ h : active M c a,Confines c (fun q => c (M.step q a)) (miss a h) (dup a h))
    (rel : Setoid I) (zero : ∀ i j,rel.r (c (e i)) (c (e j)) ↔ rel.r i j)
    (each : ∀ a i j,rel.r (ret M e c [a] i) (ret M e c [a] j) ↔ rel.r i j)
    (edge : ∀ a h,rel.r (miss a h) (dup a h)) : ∀ i j : I,rel.r i j := by
  apply trivial M hs e c onto base rel zero each
  intro a q z same
  by_cases on : active M c a
  · by_cases eq : c (M.step q a)=c (M.step z a)
    · rw [eq]
    obtain ⟨left,right⟩:=pins a on q z same eq
    dsimp only at left right
    rcases left with l|l <;> rcases right with r|r <;> rw [l,r]
    · exact edge a on
    · exact rel.iseqv.symm (edge a on)
  · rw [passive M c a on q z same]

#print axioms trivial
#print axioms weak
end SaturatedQuotient
