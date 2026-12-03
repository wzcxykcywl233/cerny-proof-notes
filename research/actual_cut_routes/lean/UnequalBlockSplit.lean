import PaidDoubling

/-! Transitive menus of true finite permutations cannot preserve a
partition with unequal physical block sizes. The counter-witness is an
actual single menu entry, before paying for any word over that menu. -/
namespace UnequalBlockSplit
open Finset SaturatedRows PaidBlockWalk BlockOrbitGraph PhysicalOrbitPrice
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem equalSizes (onto : Function.Surjective E) (B : ℕ)
    (perms : ∀u : Window A B,Function.Injective (ret M e c u.val))
    (conn : ∀x y,name M e c E B x=name M e c E B y)
    (invar : ∀u : Window A B,∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k)) :
    ∀x y,(block E x).card=(block E y).card := by
  classical
  intro x y
  obtain ⟨w,_,hit⟩:=BlockOrbitGraph.fromOrbit M e c E onto B perms x y (conn x y)
  let g (i : I):=(menu M e c B).evalFrom i (w.map Prod.fst)
  let f (b : C):=(table M e c E B).evalFrom b w
  have perm : Function.Bijective g:=Finite.injective_iff_bijective.mp (OrbitLocator.acts M e c perms _)
  have agrees (i : I): E (g i)=f (E i):=PaidArrowLocator.simulate M e c E invar w i
  have all : Function.Surjective f:=by
    intro b;obtain ⟨i,rfl⟩:=onto b;obtain ⟨k,rfl⟩:=perm.2 i;exact ⟨E k,(agrees k).symm⟩
  have inj : Function.Injective f:=Finite.injective_iff_surjective.mpr all
  have imageEq : (block E x).image g=block E y := by
    ext q
    constructor
    · intro hq
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hq
      apply (mem_block _ _ _).mpr
      rw [agrees,(mem_block _ _ _).mp hk];exact hit
    · intro hq
      obtain ⟨k,rfl⟩:=perm.2 q
      refine mem_image.mpr ⟨k,(mem_block _ _ _).mpr (inj ?_),rfl⟩
      exact (agrees k).symm.trans (((mem_block _ _ _).mp hq).trans hit.symm)
  rw [←imageEq,card_image_of_injective _ perm.1]

theorem actual (onto : Function.Surjective E) (B : ℕ) (v : List A)
    (decoder : ∀q,e (c q)=M.evalFrom q v)
    (perms : ∀u : Window A B,Function.Injective (ret M e c u.val))
    (conn : ∀x y,name M e c E B x=name M e c E B y)
    (unequal : ∃x y,(block E x).card≠(block E y).card) :
    ∃(z : List A) (g : I → I) (i k : I),z.length≤B+v.length ∧ Function.Injective g ∧
      (∀j,M.evalFrom (e j) z=e (g j)) ∧ E i=E k ∧ E (g i)≠E (g k) := by
  classical
  obtain ⟨x,y,diff⟩:=unequal
  have split : ¬ (∀u : Window A B,∀i k,E i=E k → E (ret M e c u.val i)=E (ret M e c u.val k)) :=
    fun holds => diff (equalSizes M e c E onto B perms conn holds x y)
  push_neg at split
  obtain ⟨u,i,k,same,apart⟩:=split
  exact ⟨u.val++v,ret M e c u.val,i,k,by simpa using Nat.add_le_add_right u.property v.length,perms u,
    fun j => by rw [DFA.evalFrom_of_append,←decoder];rfl,same,apart⟩

#print axioms equalSizes
#print axioms actual
end UnequalBlockSplit
