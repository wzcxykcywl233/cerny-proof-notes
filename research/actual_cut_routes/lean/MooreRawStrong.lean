import MooreNumericalReset
import SaturatedRaw

/-! The only depth test is the cardinality of the image of a physical
word v ++ u ++ v, evaluated in the original automaton. -/
namespace MooreRawStrong
open Finset SaturatedRaw SaturatedRows PhysicalOrbitPrice
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

theorem image_append (M : DFA A Q) (v w : List A) :
    img M (v++w)=(img M v).image (fun q => M.evalFrom q w) :=by
  classical
  unfold img
  simpa only [Function.comp_def,DFA.evalFrom_of_append] using
    (image_comp (s:=univ) (f:=fun q => M.evalFrom q v) (g:=fun q => M.evalFrom q w))

theorem returns_iff (M : DFA A Q) (v u : List A) :
    (img M (v++u++v)).card=(img M v).card ↔
    Function.Injective (ret M (Subtype.val : Core M v → Q) (label M v) u) :=by
  classical
  rw [List.append_assoc,image_append,card_image_iff]
  constructor
  · intro inj i j eq
    apply Subtype.ext
    apply inj i.property j.property
    exact (returns M v u i).symm.trans ((congrArg Subtype.val eq).trans (returns M v u j))
  · intro inj i ie j je eq
    have same : ret M Subtype.val (label M v) u ⟨i,ie⟩=ret M Subtype.val (label M v) u ⟨j,je⟩ :=
      Subtype.ext ((returns M v u ⟨i,ie⟩).trans (eq.trans (returns M v u ⟨j,je⟩).symm))
    exact congrArg Subtype.val (inj same)

theorem table (M : DFA A Q) (v : List A) (D : ℕ)
    (sc : ∀p q : Q,∃u : List A,M.evalFrom p u=q) (sync : M.IsSynchronizing)
    (short : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card)
    (room : Fintype.card Q-(img M v).card-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-(img M v).card-D; 2^(2*η+1)-η-1<D+1) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+
      2*(img M v).card*(3*(Fintype.card Q-(img M v).card)+3*(img M v).card*(v.length+1))+
      2*(img M v).card*(Fintype.card Q-(img M v).card+1+v.length) :=
  MooreNumericalReset.table M (img M v) (label M v) D v sc sync (fun _ => rfl)
    (fun u => (returns_iff M v _).mp (short _ u.property)) room large

#print axioms returns_iff
#print axioms table
end MooreRawStrong
