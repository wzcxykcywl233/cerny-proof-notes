import MooreQuadratic
/-! State the numerical criterion with one inequality. The first
singular depth is the minimum of actual singular word lengths. -/
namespace MooreDepthCriterion
open Finset SaturatedRaw MooreRawAll
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

theorem room_of_large (η D : ℕ) (large : threshold η<D+1) : η+2≤D+1:=by
  have grow (n : ℕ) : 2*n+2≤2^(2*n+1):=by
    induction n with
    | zero => decide
    | succ n ih =>
      have mul : 2^(2*(n+1)+1)=2^(2*n+1)*4:=by
        rw [show 2*(n+1)+1=2*n+1+2 by omega,Nat.pow_add 2 (2*n+1) 2]
      rw [mul];omega
  have bound:=grow η
  unfold threshold at large;omega

def singular (M : DFA A Q) (v : List A) (n : ℕ) : Prop :=
    ∃u : List A,u.length=n ∧ (img M (v++u++v)).card<(img M v).card

theorem existsSingular (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (many : 1<(img M v).card) :
    ∃n,singular M v n:=by
  classical
  obtain ⟨w,z,h⟩:=sync
  have one : (img M (v++w++v)).card≤1:=by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,_,rfl⟩:=mem_image.mp hi;obtain ⟨q,_,rfl⟩:=mem_image.mp hj
    simp only [DFA.evalFrom_of_append,h]
  exact ⟨_,w,rfl,one.trans_lt many⟩

noncomputable def depth (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (many : 1<(img M v).card) : ℕ :=
  @Nat.find (singular M v) (Classical.decPred _) (existsSingular M sync v many)

theorem shortest (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (many : 1<(img M v).card) :
    singular M v (depth M sync v many) ∧
    ∀u : List A,u.length<depth M sync v many → (img M (v++u++v)).card=(img M v).card:=by
  classical
  refine ⟨Nat.find_spec _,?_⟩
  intro u early
  have le : (img M (v++u++v)).card≤(img M v).card:=by
    rw [List.append_assoc,MooreRawStrong.image_append];exact card_image_le
  apply le_antisymm le;by_contra! smaller
  exact Nat.find_min (existsSingular M sync v many) early ⟨u,rfl,smaller⟩

theorem word (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (many : 1<(img M v).card)
    (large : let d:=depth M sync v many;threshold (Fintype.card Q-(img M v).card+1-d)<d) :
    ∃z : List A,M.IsSynchronizingWord z ∧
      z.length≤8*Fintype.card Q*(img M v).card+10*v.length*(img M v).card^2:=by
  let d:=depth M sync v many
  let e:=Fintype.card Q-(img M v).card
  change threshold (e+1-d)<d at large
  have pos : 0<d:=by omega
  have eta : e+1-d=e-(d-1):=by omega
  have eq : d-1+1=d:=by omega
  rw [eta] at large
  have thresholdAt : threshold (e-(d-1)) < (d-1)+1:=by
    simpa only [eq] using large
  exact MooreQuadratic.word M sync v (d-1)
    (fun u ul => (shortest M sync v many).2 u (show u.length<d by omega))
    (room_of_large _ _ thresholdAt) thresholdAt

#print axioms shortest
#print axioms word
end MooreDepthCriterion
