import ConditionalUniformReset

/-! Alternative entry to the physical table theorem. A family of actual
one-defect returns whose simultaneous short-permutation translates form
a weakly connected graph suffices at every invariant block phase. -/
namespace OrbitalSeedReset
open Finset SaturatedRows PhysicalOrbitPrice BlockOrbitGraph UniformPhaseData
open scoped Classical
variable {A Q Z : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q) (c : Q → ↑R)
local notation "inc" => (Subtype.val : R → Q)

def arc (D : ℕ) (tail head : Z → ↑R) (i k : ↑R) :=
  ∃(z : Z) (u : List (Window A D)), (menu M inc c D).evalFrom (tail z) u=i ∧ (menu M inc c D).evalFrom (head z) u=k

theorem sameWord {C : Type*} (E : ↑R → C) (D : ℕ) (inv : invariant M inc c E D)
    (u : List (Window A D)) (i k : ↑R) (together : E i=E k) :
    E ((menu M inc c D).evalFrom i u)=E ((menu M inc c D).evalFrom k u) := by
  induction u generalizing i k with
  | nil => exact together
  | cons a u ih => exact ih _ _ (inv a i k together)

theorem distinguishes {C : Type*} (E : ↑R → C) (D : ℕ) (inv : invariant M inc c E D)
    (tail head : Z → ↑R) (edges : ∀i k,Relation.EqvGen (arc M R c D tail head) i k)
    (many : ∃i k,E i≠E k) : ∃z,E (tail z)≠E (head z) := by
  by_contra! all
  have inside (i k : ↑R) (h : Relation.EqvGen (arc M R c D tail head) i k) : E i=E k := by
    induction h with
    | rel i k link =>
      obtain ⟨z,u,rfl,rfl⟩:=link
      exact sameWord M R c E D inv u _ _ (all z)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨i,k,apart⟩:=many
  exact apart (inside i k (edges i k))

theorem table (D F : ℕ) (Dpos : 0<D) (v : List A) (entry : ∀q,M.evalFrom q v∈R)
    (decoder : ∀q,inc (c q)=M.evalFrom q v)
    (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (connected : ∀x y,name M inc c (id : ↑R → ↑R) D x=name M inc c id D y)
    (tail head : Z → ↑R) (word : Z → List A) (g : Z → ↑R → ↑R) (coefficient : Z → ℚ)
    (raw : ∀z,(word z).length≤F ∧ (∀j,M.evalFrom (inc j) (word z)=inc (g z j)) ∧
       0<coefficient z ∧ CoarsePhysicalSeed.defect (g z)=coefficient z • (atom (tail z)-atom (head z)))
    (edges : ∀i k,Relation.EqvGen (arc M R c D tail head) i k) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*R.card*(3*(Fintype.card Q-R.card)+3*R.card*(v.length+1))+2*R.card*(max F (D+v.length)) := by
  apply ConditionalUniformReset.table M R c D _ Dpos v entry decoder (le_max_right ..) perms connected
  intro S nontrivial _ inv
  have many : ∃i k,Quotient.mk S i≠Quotient.mk S k := by
    by_contra! all;exact nontrivial (fun i k => Quotient.exact (all i k))
  obtain ⟨z,split⟩:=distinguishes M R c _ D inv tail head edges many
  obtain ⟨price,action,positive,shape⟩:=raw z
  refine ⟨word z,g z,price.trans (le_max_left ..),action,Or.inl ⟨tail z,head z,coefficient z,split,positive,?_⟩⟩
  rw [shape,map_smul,map_sub,push_atom,push_atom]

#print axioms table
end OrbitalSeedReset
