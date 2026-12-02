import Mathlib

namespace CernyCoprimeOrbits
open MulAction

private theorem ci {G Z : Type*} [Group G] [MulAction G Z] (z : Z) : Nat.card (orbit G z) = (stabilizer G z).index := Nat.card_congr (orbitEquivQuotientStabilizer G z)

/-- Coprime orbit cardinalities force simultaneous motion on two chosen tracks. -/
theorem simultaneous {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (x : X) (y : Y)
    (cop : (Nat.card (orbit G x)).Coprime (Nat.card (orbit G y))) :
    ∀ x' ∈ orbit G x, ∀ y' ∈ orbit G y, ∃ g : G, g • x = x' ∧ g • y = y' := by
  classical
  let T := orbit G (x,y)
  let A := orbit G x
  let B := orbit G y
  let fst (t : T) : A := ⟨t.val.1,by obtain ⟨g,h⟩ := t.property; exact ⟨g,congrArg Prod.fst h⟩⟩
  let snd (t : T) : B := ⟨t.val.2,by obtain ⟨g,h⟩ := t.property; exact ⟨g,congrArg Prod.snd h⟩⟩
  let f (t : T) : A × B := (fst t,snd t)
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun v : A × B => v.1.val) h) (congrArg (fun v : A × B => v.2.val) h))
  have left : stabilizer G (x,y) ≤ stabilizer G x := fun _ h => congrArg Prod.fst (mem_stabilizer_iff.mp h)
  have right : stabilizer G (x,y) ≤ stabilizer G y := fun _ h => congrArg Prod.snd (mem_stabilizer_iff.mp h)
  have dvd : Nat.card A * Nat.card B ∣ Nat.card T := by
    apply cop.mul_dvd_of_dvd_of_dvd
    · change Nat.card (orbit G x) ∣ Nat.card (orbit G (x,y))
      rw [ci (G:=G) x,ci (G:=G) (x,y)]
      exact Subgroup.index_dvd_of_le left
    · change Nat.card (orbit G y) ∣ Nat.card (orbit G (x,y))
      rw [ci (G:=G) y,ci (G:=G) (x,y)]
      exact Subgroup.index_dvd_of_le right
  have nonempty : Nonempty T := ⟨⟨(x,y),mem_orbit_self _⟩⟩
  have card : Nat.card (A × B) ≤ Nat.card T := by
    rw [Nat.card_prod]
    exact Nat.le_of_dvd Nat.card_pos dvd
  have onto : Function.Surjective f := by
    letI := Fintype.ofFinite T
    letI := Fintype.ofFinite (A × B)
    by_contra h
    have lt := Fintype.card_lt_of_injective_not_surjective f inj h
    simp only [Nat.card_eq_fintype_card] at card
    omega
  intro a ha b hb
  obtain ⟨t,ht⟩ := onto (⟨a,ha⟩,⟨b,hb⟩)
  obtain ⟨g,hg⟩ := t.property
  exact ⟨g,(congrArg Prod.fst hg).trans (congrArg (fun v : A × B => v.1.val) ht),
    (congrArg Prod.snd hg).trans (congrArg (fun v : A × B => v.2.val) ht)⟩

#print axioms simultaneous
end CernyCoprimeOrbits
