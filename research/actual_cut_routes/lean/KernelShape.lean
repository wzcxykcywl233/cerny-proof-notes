import KernelSpectrum

/-! A check using only the extreme *actual* fibre cardinalities before and
after the compression. The ratio bound is the product of the two diameters;
the fibres within a single image need not have the same cardinality. -/
namespace KernelShape
open Finset KernelTickets KernelSpectrum
variable {Q I J : Type*} [DecidableEq I] [DecidableEq J]

theorem merged_size (S : Finset Q) (f : Q → I) (g : I → J) (a : ℕ)
    (low : ∀ i∈S.image f,a≤degree S f i) (drop : ((S.image f).image g).card<(S.image f).card) :
    ∃ y∈(S.image f).image g,2*a≤degree S (g ∘ f) y := by
  classical
  have coll : ∃ i∈S.image f,∃ j∈S.image f,g i=g j ∧ i≠j := by
    by_contra! inj
    have eq:=card_image_of_injOn (show Set.InjOn g (S.image f) from fun i hi j hj => inj i hi j hj)
    omega
  obtain ⟨i,hi,j,hj,same,ne⟩:=coll
  let U:=S.filter (fun x => f x=i)
  let V:=S.filter (fun x => f x=j)
  have dis : Disjoint U V := disjoint_left.mpr (by
    intro x hx hy;exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  have incl : U∪V ⊆ S.filter (fun x => (g ∘ f) x=g i) := by
    intro x hx;rcases mem_union.mp hx with hx|hx
    · obtain ⟨mem,h⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨mem,congrArg g h⟩
    · obtain ⟨mem,h⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨mem,(congrArg g h).trans same.symm⟩
  have total := card_le_card incl
  rw [card_union_of_disjoint dis] at total
  have pr : degree S f i+degree S f j≤degree S (g ∘ f) (g i) := total
  have x:=low _ hi;have y:=low _ hj
  exact ⟨g i,mem_image_of_mem _ hi,by omega⟩

theorem no_singletons (S : Finset Q) (f : Q → I) (g : I → J) (a A b B : ℕ)
    (old : ∀ i∈S.image f,a≤degree S f i ∧ degree S f i≤A)
    (new : ∀ y∈(S.image f).image g,b≤degree S (g ∘ f) y ∧ degree S (g ∘ f) y≤B)
    (near : A*B<2*a*b) (drop : ((S.image f).image g).card<(S.image f).card) :
    (unmerged (S.image f) g).card=0 := by
  classical
  obtain ⟨y,hy,ybig⟩:=merged_size S f g a (fun i hi => (old i hi).1) drop
  have merge : 2*a≤B := ybig.trans (new y hy).2
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x,hx,_,_,eq⟩:=solo S f g z hz
  have small : b≤A := (new z (mem_filter.mp hz).1).1.trans (eq.ge.trans (old x hx).2)
  have bad:=Nat.mul_le_mul merge small
  rw [Nat.mul_comm B A] at bad
  omega

#print axioms no_singletons
end KernelShape
