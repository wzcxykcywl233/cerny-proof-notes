import DirectedComponents
import SaturatedSeparation

/-! A plateau of both component counts forces full strong connectivity,
provided the full directed orbit of the seed edges is strongly connected. -/
namespace DirectedPlateau
open DirectedComponents SaturatedSeparation
variable {I A : Type*} [Fintype I] [DecidableEq I]

def graph (E : I → I → Prop) : Network I where
  path := Relation.ReflTransGen E
  refl _ := .refl
  trans := Relation.ReflTransGen.trans

def edges (g : A → I → I) (E : I → I → Prop) (bound : List A → Prop) (x y : I) :=
  ∃ i j : I,E i j ∧ ∃ w : List A,bound w ∧ walk g i w=x ∧ walk g j w=y

def anywhere (g : A → I → I) (E : I → I → Prop) := graph (edges g E (fun _ => True))
def bounded (g : A → I → I) (E : I → I → Prop) (n : ℕ) := graph (edges g E (fun w => w.length≤n))
def Strong (P : Network I) := ∀ x y,P.path x y

theorem propagate (E : I → I → Prop) (S : I → Prop) (step : ∀ x y,E x y → S x → S y) {x y : I}
    (path : (graph E).path x y) : S x → S y := by
  induction path with
  | refl => exact id
  | tail _ e ih => exact fun s => step _ _ e (ih s)

theorem iffMap {X : Type*} [Finite X] (p : X → X) (inj : Function.Injective p)
    (R : X → Prop) (closed : ∀ x,R x → R (p x)) (x : X) : R (p x) ↔ R x := by
  let S : Set X:=R
  have maps : Set.MapsTo p S S := fun x h => closed x h
  have all:=((Set.toFinite S).injOn_iff_bijOn_of_mapsTo maps).mp inj.injOn
  refine ⟨?_,closed x⟩
  intro h;obtain ⟨z,hz,eq⟩:=all.surjOn (show p x∈S from h);exact inj eq ▸ hz

theorem bothMap (R : Setoid I) (p : I → I) (inj : Function.Injective p) (ok : ∀ x y,R.r x y → R.r (p x) (p y)) (x y : I) :
    R.r (p x) (p y) ↔ R.r x y := by
  apply iffMap (fun z : I×I => (p z.1,p z.2)) _ (fun z => R.r z.1 z.2) (fun z => ok z.1 z.2) (x,y)
  exact fun x y h => Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))

theorem sameStep (g : A → I → I) (E : I → I → Prop) (P T : Network I) (inc : Extends P T)
    (base : ∀ x y,E x y → P.path x y) (move : ∀ a x y,P.path x y → T.path (g a x) (g a y))
    (inj : ∀ a,Function.Injective (g a)) (equalParts : count P=count T) (equalSinks : last P=last T)
    (connected : Strong (anywhere g E)) : Strong P := by
  let C:=both P
  have per (a : A) (x y : I) : C.r (g a x) (g a y) ↔ C.r x y := by
    apply bothMap C _ (inj a) _ x y
    intro i j h
    exact (same P _ _).mp (partBack P T inc equalParts ((same T _ _).mpr ⟨move _ _ _ h.1,move _ _ _ h.2⟩))
  have pw (w : List A) (x y : I) : C.r (walk g x w) (walk g y w) ↔ C.r x y := by
    induction w generalizing x y with
    | nil => rfl
    | cons a w ih => exact (ih _ _).trans (per a x y)
  have sk (a : A) (x : I) : sink P (g a x) ↔ sink P x := by
    have backwards (q : I) : sink P (g a q) → sink P q := by
      intro dst z path
      have qz:=move a q z path
      have old:=partBack P T inc equalParts ((same T _ _).mpr ⟨qz,(sinkSame P T inc equalParts equalSinks _).mpr dst _ qz⟩)
      exact ((per a q z).mp ((same P _ _).mp old)).2
    have pair:=iffMap (g a) (inj a) (fun q => ¬sink P q) (fun q nq h => nq (backwards q h)) x
    exact ⟨backwards x,fun h => Classical.byContradiction (fun bad => (pair.mp bad) h)⟩
  have sw (w : List A) (x : I) : sink P (walk g x w) ↔ sink P x := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact (ih _).trans (sk a x)
  have closed (i j : I) (edge : edges g E (fun _ => True) i j) (si : sink P i) : sink P j := by
    obtain ⟨x,y,e,w,_,rfl,rfl⟩:=edge
    have sx:=(sw w x).mp si
    have xy:=base x y e
    exact (sw w y).mpr (transfer P ((same P _ _).mpr ⟨xy,sx _ xy⟩) sx)
  have allSink (z : I) : sink P z := by
    obtain ⟨y,_,sy⟩:=terminal P z
    exact propagate _ (sink P) closed (connected y z) sy
  intro x y
  have stay (i j : I) (edge : edges g E (fun _ => True) i j) : C.r i j := by
    obtain ⟨u,v,h,w,_,rfl,rfl⟩:=edge
    have uv:=base u v h
    exact (pw w u v).mpr ⟨uv,allSink u v uv⟩
  exact (show C.r x y from propagate _ (fun q => C.r x q)
    (fun i j e seen => C.iseqv.trans seen (stay i j e)) (connected x y) (C.iseqv.refl x)).1

#print axioms sameStep
end DirectedPlateau
