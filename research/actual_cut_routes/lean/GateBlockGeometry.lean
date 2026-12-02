import DefectRow

/-! A rank-defect-one map whose kernel and omitted point lie in a two-point
block splits into a collapse on that block and a permutation on its complement
as soon as one of the two kernel points remains in the block. -/
namespace GateBlockGeometry
open Finset DefectRow
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem block (s : I → I) (h : Witness s) (K : Finset I) (ker : h.ker=K)
    (miss : h.missed∈K) (retained : ∃ i∈K,s i∈K) :
    ∃ b∈K,(∀ i∈K,s i=b) ∧ Kᶜ.image s=Kᶜ := by
  classical
  obtain ⟨i,hi,hb⟩ := retained
  let b := s i
  have keep (x : I) (hx : x∈K) : s x=b := h.same x (ker ▸ hx) i (ker ▸ hi)
  have missed (x : I) : s x≠h.missed := by
    have mem := mem_image_of_mem s (mem_univ x)
    rw [h.range] at mem
    exact (mem_erase.mp mem).1
  have eq : ({b,h.missed}:Finset I)=K := eq_of_subset_of_card_le
    (by intro q hq;rcases mem_insert.mp hq with he|he;exact he ▸ hb;exact (mem_singleton.mp he) ▸ miss)
    (by rw [card_pair (missed i),←ker,h.size])
  refine ⟨b,hb,keep,?_⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply mem_compl.mpr
    intro inside
    have one : s x=b ∨ s x=h.missed := by simpa [←eq] using inside
    have hit := one.resolve_right (missed x)
    have xi : x≠i := fun h => (mem_compl.mp hx) (h ▸ hi)
    exact (mem_compl.mp hx) (ker ▸ (h.only x i xi hit).1)
  · intro y hy
    have neq : y≠h.missed := fun eq => (mem_compl.mp hy) (eq ▸ miss)
    have mem : y∈univ.image s := h.range ▸ mem_erase.mpr ⟨neq,mem_univ _⟩
    obtain ⟨x,_,sx⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨x,mem_compl.mpr (fun hx => (mem_compl.mp hy) (sx ▸ (keep x hx) ▸ hb)),sx⟩

theorem crosses_in (p : Equiv.Perm I) (K : Finset I) (cross : ¬∀ i,p i∈K ↔ i∈K) :
    ∃ a∈Kᶜ,p a∈K := by
  classical
  by_contra! none
  have inc : Kᶜ.image p⊆Kᶜ := image_subset_iff.mpr (fun x hx => mem_compl.mpr (none x hx))
  have eq : Kᶜ.image p=Kᶜ := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ p.injective])
  apply cross
  intro i
  constructor
  · intro h;by_contra out;exact none i (mem_compl.mpr out) h
  · intro hi;by_contra out
    have mem : p i∈Kᶜ.image p := by rw [eq];exact mem_compl.mpr out
    obtain ⟨x,hx,hit⟩ := mem_image.mp mem
    exact (mem_compl.mp hx) (p.injective hit ▸ hi)

theorem classify (s : I → I) (bad : ¬Function.Injective s) :
    (univ.image s).card+2≤Fintype.card I ∨ Nonempty (Witness s) := by
  classical
  by_cases low : (univ.image s).card+2≤Fintype.card I
  · exact Or.inl low
  apply Or.inr
  apply witness _ _ bad
  have cap := (univ.image s).card_le_univ
  have no : (univ.image s).card≠(univ : Finset I).card := by
    intro eq;exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  rw [card_univ] at no;omega

#print axioms block
end GateBlockGeometry
