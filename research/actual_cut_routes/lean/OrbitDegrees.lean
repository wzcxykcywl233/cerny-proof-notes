import OrbitPairClasses
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! An edge orbit on six transitive labels has three times its common degree
many edges. Each matching class has exactly three edges. -/
namespace OrbitDegrees
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges
open OrbitPairClasses

theorem incidence (E : Family) (valid : ∀ U∈E,U.card=2) (x : I) :
    (E.filter (fun U => x∈U)).card=(nb E x).card := by
  classical
  let pair (y : I) : Edge := {x,y}
  have eq : E.filter (fun U => x∈U)=(nb E x).image pair := by
    ext U
    constructor
    · intro h
      obtain ⟨e,mem⟩ := mem_filter.mp h
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (valid U e)
      rcases (show x=i ∨ x=j by simpa using mem) with rfl|rfl
      · exact mem_image.mpr ⟨j,(mem_nb _ _ _).mpr ⟨ne,e⟩,rfl⟩
      · exact mem_image.mpr ⟨i,(mem_nb _ _ _).mpr ⟨ne.symm,by simpa [Finset.pair_comm] using e⟩,Finset.pair_comm _ _⟩
    · intro h;obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨((mem_nb _ _ _).mp hy).2,by simp [pair]⟩
  rw [eq,card_image_of_injOn]
  intro y hy z hz same
  have mem : y∈pair z := same ▸ (show y∈pair y by simp [pair])
  exact (show y=x ∨ y=z by simpa [pair] using mem).resolve_left ((mem_nb _ _ _).mp hy).1.symm

theorem grade (E : Family) (valid : ∀ U∈E,U.card=2) (d : ℕ) (reg : ∀ x,(nb E x).card=d) :
    E.card=3*d := by
  classical
  let r (U : Edge) (i : I) := i∈U
  have ct := Finset.card_mul_eq_card_mul r (s:=E) (t:=(univ : Finset I)) (m:=2) (n:=d)
    (fun U hu => by simpa [r,Finset.bipartiteAbove] using valid U hu)
    (fun i _ => (incidence _ valid i).trans (reg i))
  simp only [card_univ,Fintype.card_fin] at ct
  omega

theorem positive (A : Set Perm) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (E : Family) (cls : E∈classes A) :
    ∃ d,0<d ∧ (∀ x,(nb E x).card=d) ∧ E.card=3*d := by
  obtain ⟨K,hk,rfl⟩ := mem_image.mp cls
  obtain ⟨d,reg⟩ := regular A K reach
  have valid (U : Edge) (hu : U∈orbitEdges A K) := (EdgeOrbitSix.size A K U hu).trans (mem_powersetCard.mp hk).2
  have eq := grade _ valid d reg
  have pos := card_pos.mpr (show (orbitEdges A K).Nonempty from ⟨K,seed _ _⟩)
  exact ⟨d,by omega,reg,eq⟩

#print axioms grade
end OrbitDegrees
