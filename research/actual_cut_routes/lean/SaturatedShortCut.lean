import SaturatedSeparation

namespace SaturatedShortCut
open Finset SaturatedRows SaturatedPhysical SaturatedRaw SaturatedSeparation
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

def generator (M : DFA A Q) (e : I → Q) (c : Q → I) : Option A → I → I
  | none => c ∘ e
  | some a => ret M e c [a]

theorem injective (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w)) :
    ∀ a,Function.Injective (generator M e c a) := by
  intro a;cases a with
  | none => exact short [] (by simp)
  | some a => exact short [a] (by simp;omega)

theorem wordInj (g : A → I → I) (each : ∀ a,Function.Injective (g a)) (w : List A) :
    Function.Injective (fun i => walk g i w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih => exact ih.comp (each a)

theorem crossing (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w)) (P : Package M e c d)
    (S : Finset I) (sn : S.Nonempty) (sp : S≠univ) :
    ∃ (a : A) (ha : active M c a) (w : List (Option A)),w.length≤Fintype.card I-2 ∧
      ¬(walk (generator M e c) (P.miss a ha) w∈S ↔ walk (generator M e c) (P.dup a ha) w∈S) := by
  classical
  let g:=generator M e c
  have inj:=injective M e c d dp short
  by_contra denied
  have seed (a : A) (ha : active M c a) : (equiv g S).r (P.miss a ha) (P.dup a ha) := by
    apply SaturatedSeparation.short g S _ _ (P.gate a ha).1
    intro w wl;by_contra diff;exact denied ⟨a,ha,w,wl,diff⟩
  have all:=P.connected (equiv g S) (fun i j => reflect g S none (inj none) i j)
    (fun a i j => reflect g S (some a) (inj _) i j) seed
  obtain ⟨x,hx⟩:=sn
  apply sp;apply eq_univ_iff_forall.mpr
  intro y;exact (all x y []).mp hx

def segment (v : List A) : Option A → List A
  | none => v
  | some a => a::v

def spelling (v : List A) (w : List (Option A)) := w.flatMap (segment v)

theorem size (v : List A) (w : List (Option A)) : (spelling v w).length≤w.length*(v.length+1) := by
  induction w with
  | nil => simp [spelling]
  | cons a w ih =>
    have single : (segment v a).length≤v.length+1 := by cases a <;> simp [segment]
    change ((segment v a)++spelling v w).length≤(w.length+1)*(v.length+1)
    rw [List.length_append,Nat.add_mul,one_mul];omega

theorem real [DecidableEq Q] (M : DFA A Q) (v : List A) (w : List (Option A)) (i : Core M v) :
    M.evalFrom i.val (spelling v w)=(walk (generator M Subtype.val (label M v)) i w).val := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have move : M.evalFrom i.val (segment v a)=(generator M Subtype.val (label M v) a i).val := by
      cases a with
      | none => rfl
      | some a => exact (returns M v [a] i).symm
    change M.evalFrom i.val (segment v a++spelling v w)=_
    rw [DFA.evalFrom_of_append,move]
    exact ih _

#print axioms crossing
end SaturatedShortCut
