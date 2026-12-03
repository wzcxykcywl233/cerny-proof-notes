import SaturatedReset

/-! The two-sign test takes only two actual bounded middle words and a
single original letter with reversed physical occupancies. -/
namespace SaturatedActualReset
open Finset SaturatedRows SaturatedLayers SaturatedPencil SaturatedEdge SaturatedPhysical SaturatedRaw SaturatedSigns SaturatedSources SaturatedOpposite
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem twoSections (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A) (d : ℕ) (r2 : 2≤(img M v).card)
    (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v)))
    (u z : List A) (ul : u.length≤d) (zl : z.length≤d) (a : A) (m t : Core M v)
    (forward : Direction (ret M Subtype.val (label M v) (u++[a])) m t)
    (reverse : Direction (ret M Subtype.val (label M v) (z++[a])) t m) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤v.length+((img M v).card-1)*(d+1+v.length+((img M v).card-2)*(v.length+1)) := by
  classical
  let I:=Core M v
  let e (x : I):=x.val
  let c:=label M v
  have ss (w : List A) (wl : w.length≤d) : Function.Injective (ret M e c w) := by
    intro i j eq;apply short w wl
    exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))
  have dr : d=Fintype.card Q-Fintype.card I := by simpa only [I,Core,Fintype.card_coe] using dim
  have nzI : Nontrivial I:=Fintype.one_lt_card_iff_nontrivial.mp (by simp only [I,Core,Fintype.card_coe];omega)
  obtain ⟨x,y,xy⟩:=exists_pair_ne I
  obtain ⟨f,q,reset⟩:=hs
  have late : ¬Function.Injective (ret M e c f) := by
    intro inj;apply xy;apply inj;simp only [ret,row,reset]
  obtain ⟨complete,counts⟩:=full M e c (onto M v) d dr ss ⟨f,late⟩
  have on : active M c a := by
    intro dead
    have zero:=dead (complete.le (gen M e u ul))
    change test M c a (diff M e u)=0 at zero
    rw [output M e c u a (ss _ (by simp;omega)) _ _ forward] at zero
    exact different forward.1.symm zero
  apply SaturatedReset.oneFlip M ⟨f,q,reset⟩ v d r2 dp dim short
  intro P
  have base : level M e (d-1)≤(push c).ker := (mono M e (Nat.sub_le _ _)).trans complete.le
  have gap : Module.finrank ℚ (level M e (d-1))+1=Module.finrank ℚ (push c).ker := by
    rw [counts _ (Nat.sub_le _ _),ker_size c (onto M v),←dr];omega
  obtain ⟨s,rest⟩:=residual _ _ base gap (diff M e P.middle) (complete.le (gen M e P.middle P.length.le))
    (first M e c d dp ss P a on) _ (complete.le (gen M e u ul))
  have zero:=previous M e c d dp ss a rest
  change test M c a (diff M e u-s • diff M e P.middle)=0 at zero
  rw [map_sub,map_smul,sub_eq_zero,output M e c u a (ss _ (by simp;omega)) _ _ forward,
      output M e c P.middle a (ss _ (by simp;omega)) _ _ (P.gate a on)] at zero
  rcases signed _ _ _ _ (P.gate a on).1 s zero with same|pos|neg
  · exact (forward.1.symm same.2).elim
  · obtain ⟨_,hv,hm⟩:=pos
    exact ⟨z,a,on,zl,by simpa only [←hv,←hm] using reverse⟩
  · obtain ⟨_,hv,hm⟩:=neg
    exact ⟨u,a,on,ul,by simpa only [←hv,←hm] using forward⟩

#print axioms twoSections
end SaturatedActualReset
