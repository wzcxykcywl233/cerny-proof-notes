import DirectedGrowth
import SaturatedShortCut

/-! In a transitive cheap permutation group, the physically forced weak
connectivity of the directed seed orbit makes it strongly connected. -/
namespace SaturatedDirected
open DirectedComponents DirectedPlateau SaturatedRows SaturatedPhysical SaturatedRaw SaturatedShortCut SaturatedSeparation
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

def seeds (M : DFA A Q) {e : I → Q} {c : Q → I} {d : ℕ} (P : Package M e c d) (x y : I) :=
  ∃ (a : A) (h : active M c a),x=P.miss a h ∧ y=P.dup a h

theorem travel (g : A → I → I) (E : I → I → Prop) (a : A) :
    ∀ x y,(anywhere g E).path x y → (anywhere g E).path (g a x) (g a y) := by
  apply Relation.ReflTransGen.lift (g a)
  intro x y e;obtain ⟨i,j,h,w,_,rfl,rfl⟩:=e
  exact ⟨i,j,h,w++[a],trivial,by simp only [append,walk],by simp only [append,walk]⟩

theorem transitive (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤ d → Function.Injective (ret M e c w)) (P : Package M e c d)
    (trans : ∀ x y : I,∃ w : List (Option A),walk (generator M e c) x w=y) :
    Strong (anywhere (generator M e c) (seeds M P)) := by
  let g:=generator M e c
  let E:=seeds M P
  let R:=anywhere g E
  have pi:=injective M e c d dp short
  have mv (a : Option A) (x y : I) : R.path (g a x) (g a y) ↔ R.path x y := by
    apply iffMap (fun z : I×I => (g a z.1,g a z.2)) _ (fun z => R.path z.1 z.2) (fun z h => travel g E a _ _ h) (x,y)
    exact fun z k h => Prod.ext (pi a (congrArg Prod.fst h)) (pi a (congrArg Prod.snd h))
  have moves (a : Option A) (x : I) (s : sink R x) : sink R (g a x) := by
    intro y h;obtain ⟨z,rfl⟩:=(Finite.injective_iff_surjective.mp (pi a)) y
    exact (mv a z x).mpr (s _ ((mv a x z).mp h))
  have words (w : List (Option A)) (x : I) (s : sink R x) : sink R (walk g x w) := by
    induction w generalizing x with
    | nil => exact s
    | cons a w ih => exact ih _ (moves a x s)
  have allSink (x : I) : sink R x := by
    obtain ⟨y,_,sy⟩:=terminal R x
    obtain ⟨w,we⟩:=trans y x
    exact we ▸ words w y sy
  have be (a : Option A) (x y : I) : (both R).r (g a x) (g a y) ↔ (both R).r x y :=
    and_congr (mv a x y) (mv a y x)
  have whole := P.connected (both R) (be none) (fun a => be (some a)) (fun a h => by
    have direct : R.path (P.miss a h) (P.dup a h) := Relation.ReflTransGen.single
      ⟨_,_,⟨a,h,rfl,rfl⟩,[],trivial,rfl,rfl⟩
    exact ⟨direct,allSink _ _ direct⟩)
  exact fun x y => (whole x y).1

#print axioms transitive
end SaturatedDirected
