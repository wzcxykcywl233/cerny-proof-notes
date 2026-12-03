import KernelTickets

/-! The old and new physical kernel histograms bound how many fibres
passed through a rank drop untouched. The estimate makes no use of
letter costs, synchronization, or uniformity of either distribution. -/
namespace KernelSpectrum
open Finset KernelTickets
variable {Q I J : Type*} [DecidableEq I] [DecidableEq J]

def bin (S : Finset Q) (f : Q → I) (b : ℕ) := (S.image f).filter (fun i => degree S f i=b)

def overlap (S : Finset Q) (f : Q → I) (h : Q → J) :=
  ∑ b∈range (S.card+1),min (bin S f b).card (bin S h b).card

theorem solo (S : Finset Q) (f : Q → I) (g : I → J) (y : J) (hy : y∈unmerged (S.image f) g) :
    ∃ x∈S.image f,g x=y ∧ (∀ i∈S.image f,g i=y → i=x) ∧ degree S f x=degree S (g ∘ f) y := by
  classical
  obtain ⟨_,one⟩ := mem_filter.mp hy
  obtain ⟨x,mem,unique⟩ := card_eq_one_iff_existsUnique.mp one
  obtain ⟨hx,hit⟩ := mem_filter.mp mem
  have only : ∀ i∈S.image f,g i=y → i=x := fun i hi eq => unique i (mem_filter.mpr ⟨hi,eq⟩)
  refine ⟨x,hx,hit,only,?_⟩
  unfold degree;congr 1;ext q
  simp only [mem_filter,Function.comp_apply]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b ▸ hit⟩,fun ⟨a,b⟩ => ⟨a,only _ (mem_image_of_mem f a) b⟩⟩

theorem bound (S : Finset Q) (f : Q → I) (g : I → J) :
    (unmerged (S.image f) g).card≤overlap S f (g ∘ f) := by
  classical
  let U:=unmerged (S.image f) g
  let h:=g ∘ f
  have orig : ∀ y : ↥U,∃ x∈S.image f,g x=y.val ∧ degree S f x=degree S h y.val := by
    intro y;obtain ⟨x,mem,eq,_,val⟩ := solo S f g y y.property;exact ⟨x,mem,eq,val⟩
  choose old hold maps same using orig
  have unique : Function.Injective old := by
    intro y z eq;apply Subtype.ext;exact (maps y).symm.trans ((congrArg g eq).trans (maps z))
  let weight (y : ↥U) := degree S h y.val
  let within:=range (S.card+1)
  have sums : Fintype.card ↥U=∑ b∈within,degree univ weight b := by
    rw [←Finset.card_univ]
    apply card_eq_sum_card_fiberwise
    intro y _;apply mem_range.mpr
    have upper : degree S h y.val≤S.card := card_filter_le _ _
    exact Nat.lt_succ_of_le upper
  have slice (b : ℕ) : degree univ weight b≤ min (bin S f b).card (bin S h b).card := by
    apply le_min
    · apply card_le_card_of_injOn old _ unique.injOn
      intro y hy;exact mem_filter.mpr ⟨hold y,(same y).trans (mem_filter.mp hy).2⟩
    · apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro y hy
      have hit := (mem_filter.mp y.property).1
      change y.val∈(S.image f).image g at hit
      rw [image_image] at hit
      exact mem_filter.mpr ⟨hit,(mem_filter.mp hy).2⟩
  change U.card≤_
  rw [←Fintype.card_coe,sums]
  exact sum_le_sum (fun b _ => slice b)

#print axioms bound
end KernelSpectrum
