import MooreRawStrong
import AbsorbingRoute

/-! Restriction to the physical set reachable from a reset state, with
all rank and short-return comparisons on the original alphabet. -/
namespace TerminalTable
open Finset SaturatedRaw
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)
def closed (C : Finset Q) := ∀x∈C,∀w : List A,M.evalFrom x w∈C
def restrict (C : Finset Q) (z : ↑C) (cl : closed M C) : DFA A ↑C where
  step q a:=⟨M.step q.val a,cl _ q.property [a]⟩
  start:=z
  accept:=∅

theorem eval (C : Finset Q) (z : ↑C) (cl : closed M C) (w : List A) :
    ∀q : ↑C,((restrict M C z cl).evalFrom q w).val=M.evalFrom q.val w :=by
  induction w with
  | nil => intro q;rfl
  | cons a w ih => intro q;exact ih _

theorem image (C : Finset Q) (z : ↑C) (cl : closed M C) (v : List A) :
    (img (restrict M C z cl) v).image Subtype.val=C.image (fun q => M.evalFrom q v) :=by
  classical
  ext y
  constructor
  · intro h;obtain ⟨x,im,rfl⟩:=mem_image.mp h;obtain ⟨q,_,rfl⟩:=mem_image.mp im
    exact mem_image.mpr ⟨q.val,q.property,(eval M C z cl v q).symm⟩
  · intro h;obtain ⟨q,qc,rfl⟩:=mem_image.mp h
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨q,qc⟩:↑C)),eval M C z cl v _⟩

theorem card (C : Finset Q) (z : ↑C) (cl : closed M C) (v : List A) :
    (img (restrict M C z cl) v).card=(C.image (fun q => M.evalFrom q v)).card := by
  rw [←image M C z cl v,card_image_of_injective _ Subtype.val_injective]

theorem short (C : Finset Q) (z : ↑C) (cl : closed M C) (v : List A) (D : ℕ)
    (ok : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card) :
    ∀u : List A,u.length≤D →
      (img (restrict M C z cl) (v++u++v)).card=(img (restrict M C z cl) v).card :=by
  intro u ul
  have h:=ok u ul
  rw [List.append_assoc,MooreRawStrong.image_append,card_image_iff] at h ⊢
  intro i ii j jj eq
  have lift (x : ↑C) (hx : x∈img (restrict M C z cl) v) : x.val∈img M v:=by
    obtain ⟨q,_,rfl⟩:=mem_image.mp hx
    rw [eval]
    exact mem_image_of_mem _ (mem_univ q.val)
  apply Subtype.ext;apply h (lift i ii) (lift j jj)
  exact (eval M C z cl _ i).symm.trans ((congrArg Subtype.val eq).trans (eval M C z cl _ j))

theorem depth (C : Finset Q) (z : ↑C) (cl : closed M C) (v : List A) (D : ℕ)
    (sync : (restrict M C z cl).IsSynchronizing)
    (ok : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card)
    (large : 1<(C.image (fun q => M.evalFrom q v)).card) :
    D≤C.card-(C.image (fun q => M.evalFrom q v)).card :=by
  classical
  let T:=restrict M C z cl
  let R:=img T v
  have sz : R.card=(C.image (fun q => M.evalFrom q v)).card:=card M C z cl v
  have nt : Nontrivial ↑R:=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe,sz];exact large)
  have kk:=FirstCoarseLoss.bounded T (Subtype.val : ↑R → ↑C) (label T v) (id : ↑R → ↑R) sync
    Subtype.val_injective Function.surjective_id (exists_pair_ne ↑R) D
    (fun u => (MooreRawStrong.returns_iff T v _).mp (short M C z cl v D ok _ u.property))
    (fun u _ _ eq => congrArg (SaturatedRows.ret T Subtype.val (label T v) u.val) eq)
  obtain ⟨w,late,bound,_⟩:=kk
  rw [Fintype.card_coe,Fintype.card_coe,sz] at bound
  omega

#print axioms depth
end TerminalTable
