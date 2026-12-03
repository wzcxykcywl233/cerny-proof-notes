import PhysicalOrbitPrice

/-! The labelled edges on blocks are multivalued. Each edge carries its
own choice of representative in its current block. -/
namespace BlockOrbitGraph
open Finset SaturatedRows PhysicalOrbitPrice
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

abbrev Section := {s : C → I // ∀ x,E (s x)=x}
abbrev Letter (E : I → C) (A : Type*) (j : ℕ) := Window A j × Section E

def table (j : ℕ) : DFA (Letter E A j) C where
  start := E (c M.start)
  accept := ∅
  step x a := E (ret M e c a.1.val (a.2.val x))

def link (j : ℕ) (x y : C) : Prop := ∃ (u : Window A j) (i : I),E i=x ∧ E (ret M e c u.val i)=y
abbrev Class (j : ℕ) := Quotient (Relation.EqvGen.setoid (link M e c E j))
def name (j : ℕ) (x : C) : Class M e c E j := Quotient.mk _ x
noncomputable def count (j : ℕ) := Nat.card (Class M e c E j)

theorem stable (j : ℕ) (u : Window A j) (i : I) :
    name M e c E j (E (ret M e c u.val i))=name M e c E j (E i):=
  Eq.symm (Quotient.sound (Relation.EqvGen.rel _ _ ⟨u,i,rfl,rfl⟩))

noncomputable def chooseSection (onto : Function.Surjective E) (i : I) : Section E := by
  classical
  refine ⟨fun b => if E i=b then i else Function.surjInv onto b,?_⟩
  intro b
  dsimp only
  split
  next h => exact h
  next => exact Function.rightInverse_surjInv onto b

theorem chosen (onto : Function.Surjective E) (i : I) : (chooseSection E onto i).val (E i)=i := by
  classical
  simp [chooseSection]

theorem fromOrbit (onto : Function.Surjective E) (j : ℕ)
    (perms : ∀ u : Window A j,Function.Injective (ret M e c u.val)) (x y : C)
    (same : name M e c E j x=name M e c E j y) :
    ∃ w : List (Letter E A j),w.length≤Fintype.card C-1 ∧ (table M e c E j).evalFrom x w=y := by
  classical
  let N:=table M e c E j
  let acc (b : C) := ∃ v : List (Letter E A j),N.evalFrom x v=b
  let S : Finset I:=univ.filter fun i => acc (E i)
  have mem (i : I) : i∈S ↔ acc (E i) := by simp [S]
  have stay (u : Window A j) (i : I) (seen : acc (E i)) : acc (E (ret M e c u i)) := by
    obtain ⟨w,hit⟩:=seen
    refine ⟨w++[(u,chooseSection E onto i)],?_⟩
    rw [DFA.evalFrom_of_append,hit]
    change E (ret M e c u.val ((chooseSection E onto i).val (E i)))=_
    rw [chosen]
  have inv (u : Window A j) (i : I) : acc (E i) ↔ acc (E (ret M e c u i)) := by
    have sub : S.image (ret M e c u.val) ⊆ S := by
      intro z hz;obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
      exact (mem _).mpr (stay u _ ((mem _).mp hk))
    have full : S.image (ret M e c u.val)=S :=
      eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (perms u)])
    refine ⟨stay u i,?_⟩
    intro h
    have z:=(mem _).mpr h
    rw [←full] at z
    obtain ⟨q,hq,hit⟩:=mem_image.mp z
    exact (perms u hit) ▸ (mem _).mp hq
  have eqv : ∀ p q,Relation.EqvGen (link M e c E j) p q → (acc p ↔ acc q) := by
    intro p q h
    induction h with
    | rel p q byLink =>
      obtain ⟨u,i,rfl,rfl⟩:=byLink
      exact inv u i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact AbsorbingRoute.path N x y ((eqv _ _ (Quotient.exact same)).mp ⟨[],rfl⟩)

def up {j J : ℕ} (h : j≤J) (u : Letter E A j) : Letter E A J := (PhysicalOrbitPrice.up h u.1,u.2)

theorem widen {j J : ℕ} (h : j≤J) (w : List (Letter E A j)) (x : C) :
    (table M e c E J).evalFrom x (w.map (up E h))=(table M e c E j).evalFrom x w := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih => exact ih _

#print axioms fromOrbit
end BlockOrbitGraph
