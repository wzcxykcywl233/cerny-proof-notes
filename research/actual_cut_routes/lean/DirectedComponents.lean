import Mathlib

/-! Finite reachability preorders: when edges are added, the number of
strong components and the number of sink components both cannot rise.
Equality of both counts preserves the partitions and the sink vertices. -/
namespace DirectedComponents
open Finset
variable {I : Type*} [Fintype I]

structure Network (I : Type*) where
  path : I → I → Prop
  refl : ∀ x,path x x
  trans : ∀ {x y z},path x y → path y z → path x z

def both (P : Network I) : Setoid I where
  r x y:=P.path x y ∧ P.path y x
  iseqv:=⟨fun x => ⟨P.refl x,P.refl x⟩,fun h => ⟨h.2,h.1⟩,fun h k => ⟨P.trans h.1 k.1,P.trans k.2 h.2⟩⟩

abbrev Class (P : Network I) := Quotient (both P)
def name (P : Network I) (x : I) : Class P := Quotient.mk (both P) x

theorem same (P : Network I) (x y : I) : name P x=name P y ↔ P.path x y ∧ P.path y x := Quotient.eq

def sink (P : Network I) (x : I) := ∀ y,P.path x y → P.path y x

theorem transfer (P : Network I) {x y : I} (eq : name P x=name P y) (sx : sink P x) : sink P y := by
  obtain ⟨xy,yx⟩:=(same P _ _).mp eq
  intro z yz;exact P.trans (sx z (P.trans xy yz)) xy

abbrev Sink (P : Network I) := {C : Class P // ∀ x,name P x=C → sink P x}

def mark (P : Network I) (x : I) (good : sink P x) : Sink P :=
  ⟨name P x,fun _ h => transfer P h.symm good⟩

noncomputable def count (P : Network I) := Nat.card (Class P)
noncomputable def last (P : Network I) := Nat.card (Sink P)

theorem terminal (P : Network I) (x : I) : ∃ y,P.path x y ∧ sink P y := by
  classical
  let R (z : I):=univ.filter (P.path z)
  have inR (u v : I) : v∈R u ↔ P.path u v := by simp [R]
  obtain ⟨y,ym,least⟩:=exists_min_image (R x) (fun z => (R z).card) ⟨x,(inR _ _).mpr (P.refl x)⟩
  have xy:=(inR _ _).mp ym
  refine ⟨y,xy,?_⟩
  intro z yz
  have le:=least z ((inR _ _).mpr (P.trans xy yz))
  have sub : R z⊆R y := fun i hi => (inR _ _).mpr (P.trans yz ((inR _ _).mp hi))
  have eq:=Finset.eq_of_subset_of_card_le sub le
  exact (inR _ _).mp (eq ▸ (inR y y).mpr (P.refl y))

def Extends (P T : Network I) := ∀ x y,P.path x y → T.path x y

def send (P T : Network I) (inc : Extends P T) : Class P → Class T :=
  Quotient.map id (fun {x y} h => ⟨inc x y h.1,inc y x h.2⟩)

theorem onto (P T : Network I) (inc : Extends P T) : Function.Surjective (send P T inc) := by
  intro w;obtain ⟨x,rfl⟩:=Quotient.exists_rep w;exact ⟨name P x,rfl⟩

theorem reduce (P T : Network I) (inc : Extends P T) : count T≤count P :=
  Nat.card_le_card_of_surjective _ (onto P T inc)

theorem partBack (P T : Network I) (inc : Extends P T) (eq : count P=count T) {x y : I}
    (later : name T x=name T y) : name P x=name P y :=
  ((onto P T inc).bijective_of_nat_card_le eq.le).1 (show send P T inc (name P x)=send P T inc (name P y) from later)

theorem oldSink (P T : Network I) (inc : Extends P T) (C : Sink T) :
    ∃ D : Sink P,send P T inc D.val=C.val := by
  obtain ⟨x,cx⟩:=Quotient.exists_rep C.val
  have tx:=C.property x cx
  obtain ⟨y,xy,good⟩:=terminal P x
  have reach:=inc _ _ xy
  refine ⟨mark P y good,?_⟩
  change name T y=C.val
  exact ((same T y x).mpr ⟨tx y reach,reach⟩).trans cx

noncomputable def chosen (P T : Network I) (inc : Extends P T) (C : Sink T) : Sink P :=
  Classical.choose (oldSink P T inc C)

theorem arrived (P T : Network I) (inc : Extends P T) (C : Sink T) :
    send P T inc (chosen P T inc C).val=C.val := Classical.choose_spec (oldSink P T inc C)

theorem inject (P T : Network I) (inc : Extends P T) : Function.Injective (chosen P T inc) := by
  intro a b eq;apply Subtype.ext
  rw [←arrived P T inc a,←arrived P T inc b,eq]

theorem fewer (P T : Network I) (inc : Extends P T) : last T≤last P :=
  Nat.card_le_card_of_injective _ (inject P T inc)

theorem sinkSame (P T : Network I) (inc : Extends P T) (eq : count P=count T) (sl : last P=last T)
    (x : I) : sink T x ↔ sink P x := by
  constructor
  · intro sx y xy;have hit:=inc _ _ xy
    have back:=partBack P T inc eq ((same T _ _).mpr ⟨hit,sx _ hit⟩)
    exact ((same P _ _).mp back).2
  · intro h
    obtain ⟨D,done⟩:=((inject P T inc).bijective_of_nat_card_le sl.le).2 (mark P x h)
    apply D.property
    have ret:=arrived P T inc D;rw [done] at ret;exact ret

theorem upper (P : Network I) : count P+last P≤2*Fintype.card I := by
  have nr : count P≤Fintype.card I := by
    rw [←Nat.card_eq_fintype_card];exact Nat.card_le_card_of_surjective _ (fun q => Quotient.exists_rep q : Function.Surjective (name P))
  have sl : last P≤count P := Nat.card_le_card_of_injective ((↑) : Sink P → Class P) Subtype.val_injective
  omega

theorem lower (P : Network I) [Nonempty I] : 2≤count P+last P := by
  let x:=Classical.arbitrary I
  letI : Nonempty (Class P):=⟨name P x⟩
  obtain ⟨y,_,good⟩:=terminal P x
  letI : Nonempty (Sink P):=⟨mark P y good⟩
  have c:=Nat.card_pos (α:=Class P);have s:=Nat.card_pos (α:=Sink P);unfold count last;omega

#print axioms sinkSame
end DirectedComponents
