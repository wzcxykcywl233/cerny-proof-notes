import SaturatedShortCut
import SaturatedOpposite

/-! Complete physical word for the two-sign saturated branch. A reverse
gate need only be witnessed for a single active original letter; the same
second transversal supplies all other reversals. -/
namespace SaturatedReset
open Finset SaturatedRows SaturatedPhysical SaturatedRaw SaturatedEdge SaturatedSeparation SaturatedShortCut
variable {I Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem route {I : Type*} [Fintype I] [DecidableEq I] (M : DFA A Q) (e : I → Q) (v : List A)
    (entrance : ∀ q,∃ i,M.evalFrom q v=e i) (L : ℕ) (x : I)
    (step : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ T : Finset I,S.card<T.card ∧
      ∃ u : List A,u.length≤L ∧ ∀ i∈T,∃ j∈S,M.evalFrom (e i) u=e j) :
    ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤v.length+(Fintype.card I-1)*L := by
  classical
  have loop (d : ℕ) : ∀ S : Finset I,S.Nonempty → Fintype.card I-S.card=d → ∃ u : List A,
      u.length≤d*L ∧ ∀ i,∃ j∈S,M.evalFrom (e i) u=e j := by
    induction d using Nat.strong_induction_on with
    | h d prev =>
      intro S sn card
      by_cases full : S=univ
      · exact ⟨[],by simp,fun i => ⟨i,full ▸ mem_univ _,rfl⟩⟩
      obtain ⟨T,grow,z,zl,map⟩:=step S sn full
      have bound:=T.card_le_univ
      have tp : T.Nonempty := card_pos.mp (by omega)
      have lower : Fintype.card I-T.card<d := by omega
      obtain ⟨w,wl,inc⟩:=prev _ lower T tp rfl
      have pay:=Nat.mul_le_mul_right L (show Fintype.card I-T.card+1≤d by omega)
      rw [Nat.succ_mul] at pay
      refine ⟨w++z,by simp;omega,?_⟩
      intro i;obtain ⟨a,hit,eq⟩:=inc i;obtain ⟨b,bh,be⟩:=map a hit
      exact ⟨b,bh,by rw [DFA.evalFrom_of_append,eq,be]⟩
  obtain ⟨u,ul,act⟩:=loop _ {x} (singleton_nonempty x) rfl
  refine ⟨v++u,⟨e x,fun q => ?_⟩,by simpa using Nat.add_le_add_left ul v.length⟩
  obtain ⟨i,eq⟩:=entrance q;obtain ⟨j,hj,eq'⟩:=act i
  rw [DFA.evalFrom_of_append,eq,eq',mem_singleton.mp hj]

theorem paid (M : DFA A Q) (v : List A) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M (fun i : Core M v => i.val) (label M v) w))
    (P : Package M Subtype.val (label M v) d)
    (rev : List A) (vl : rev.length≤d)
    (opposite : ∀ a,∀ h : active M (label M v) a,Direction (ret M (fun i : Core M v => i.val) (label M v) (rev++[a])) (P.dup a h) (P.miss a h)) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤v.length+((img M v).card-1)*(d+1+v.length+((img M v).card-2)*(v.length+1)) := by
  classical
  let R:=Core M v
  let g:=generator M (fun i : R => i.val) (label M v)
  let L:=d+1+v.length+((img M v).card-2)*(v.length+1)
  have rc : Fintype.card R=(img M v).card:=Fintype.card_coe _
  suffices goal : ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤v.length+(Fintype.card R-1)*L by simpa only [rc] using goal
  apply route (I:=R) M Subtype.val v (fun q => ⟨label M v q,rfl⟩) L (label M v M.start)
  intro S sn proper
  obtain ⟨a,h,w,wl,cut⟩:=crossing M Subtype.val (label M v) d dp short P S sn proper
  let p : Equiv.Perm R:=Equiv.ofBijective (fun i => walk g i w)
    ((Finite.injective_iff_bijective).mp (wordInj g (injective M _ _ d dp short) w))
  let T:=S.image p.symm
  have tc : T.card=S.card := card_image_of_injective _ p.symm.injective
  have memT (i : R) : i∈T ↔ p i∈S := by
    constructor
    · intro hi;obtain ⟨j,sj,rfl⟩:=mem_image.mp hi;simpa using sj
    · intro hi;exact mem_image.mpr ⟨p i,hi,p.symm_apply_apply i⟩
  have cut' : ¬(P.miss a h∈T ↔ P.dup a h∈T) := by
    intro eq;exact cut ((memT _).symm.trans (eq.trans (memT _)))
  obtain ⟨z,zl,inc⟩ : ∃ z : List A,z.length≤d ∧
      (univ.filter (fun i : R => ret M (fun i : Core M v => i.val) (label M v) (z++[a]) i∈T)).card=T.card+1 := by
    by_cases hd : P.dup a h∈T
    · have hm : P.miss a h∉T := fun h' => cut' ⟨fun _ => hd,fun _ => h'⟩
      exact ⟨P.middle,P.length.le,gain _ _ _ (P.gate a h) T hd hm⟩
    · have hm : P.miss a h∈T := by by_contra off;exact cut' ⟨fun h => (off h).elim,fun h => (hd h).elim⟩
      exact ⟨rev,vl,gain _ _ _ (opposite a h) T hm hd⟩
  let U:=univ.filter (fun i : R => ret M (fun i : Core M v => i.val) (label M v) (z++[a]) i∈T)
  have uc : U.card=S.card+1 := inc.trans (by rw [tc])
  have small : w.length≤(img M v).card-2 := by simpa only [Fintype.card_coe] using wl
  have price:=(size v w).trans (Nat.mul_le_mul_right (v.length+1) small)
  refine ⟨U,by omega,((z++[a])++v)++spelling v w,by dsimp [L];simp only [List.length_append,List.length_singleton];omega,?_⟩
  intro i hi
  let j:=ret M (fun i : Core M v => i.val) (label M v) (z++[a]) i
  have hit : p j∈S := (memT j).mp (mem_filter.mp hi).2
  exact ⟨p j,hit,by rw [DFA.evalFrom_of_append,←returns,real];rfl⟩

theorem oneFlip (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A) (d : ℕ)
    (r2 : 2≤(img M v).card) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v)))
    (flip : ∀ P : Package M Subtype.val (label M v) d,∃ (rev : List A) (a : A) (h : active M (label M v) a),
      rev.length≤d ∧ Direction (ret M (fun i : Core M v => i.val) (label M v) (rev++[a])) (P.dup a h) (P.miss a h)) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤v.length+((img M v).card-1)*(d+1+v.length+((img M v).card-2)*(v.length+1)) := by
  classical
  obtain ⟨P⟩:=raw M hs v d r2 dp dim short
  have ss (w : List A) (wl : w.length≤d) : Function.Injective (ret M (fun i : Core M v => i.val) (label M v) w) := by
    intro i j eq;apply short w wl
    exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))
  have nz : Nontrivial (Core M v):=Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_coe];omega)
  obtain ⟨x,y,xy⟩:=exists_pair_ne (Core M v)
  obtain ⟨f,z,reset⟩:=hs
  have late : ¬Function.Injective (ret M (fun i : Core M v => i.val) (label M v) f) := by
    intro inj;apply xy;apply inj;simp only [ret,row,reset]
  obtain ⟨rev,a,on,vl,edge⟩:=flip P
  exact paid M v d dp ss P rev vl (SaturatedOpposite.all M _ _ (onto M v) d dp
    (by simpa only [Fintype.card_coe] using dim) ss ⟨f,late⟩ P rev vl a on edge)

#print axioms paid
#print axioms oneFlip
end SaturatedReset
