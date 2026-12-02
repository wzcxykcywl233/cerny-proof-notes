import TenOrbitEntry
import FivePointReturns

namespace TenOrbitEntry
open TenMoves Finset MulAction

/-- A full point-orbit guarantees a generating letter crossing each nonconstant
Boolean cut in the prescribed direction. -/
theorem crosses_of_full (A : Set (Equiv.Perm I)) (x : I)
    (full : orbit (Subgroup.closure A) x=Set.univ) : FiveFamilyCover.Crosses A := by
  classical
  intro c ht hf
  by_contra! no
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hf
  have hij : j∈orbit (Subgroup.closure A) i := by
    have ih : i∈orbit (Subgroup.closure A) x := full ▸ Set.mem_univ _
    rw [orbit_eq_iff.mpr ih,full]; trivial
  obtain ⟨g,hg⟩ := hij
  have mem : g.val∈Submonoid.closure A := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact g.property
  have always : ∀ (b : Equiv.Perm I), b∈Submonoid.closure A →
      ∀ k, c k=true → c (b k)=true := by
    intro b h
    induction h using Submonoid.closure_induction with
    | mem z hz =>
      intro k hk
      have stay := no z hz k hk
      cases h : c (z k) <;> simp_all
    | one => exact fun _ h => h
    | mul a b _ _ ha hb => exact fun k hk => ha (b k) (hb k hk)
  have := always g.val mem i hi
  change g.val i=j at hg
  rw [hg,hj] at this
  contradiction

theorem orbit_iff_apply (H : Subgroup (Equiv.Perm I)) (g : H) (i j : I) :
    g.val i ∈ orbit H j ↔ i ∈ orbit H j := by
  change g • i ∈ orbit H j ↔ i ∈ orbit H j
  rw [← orbit_eq_iff, ← orbit_eq_iff, orbit_smul]

#print axioms crosses_of_full
end TenOrbitEntry
