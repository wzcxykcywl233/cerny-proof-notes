import SaturatedSources

/-! An opposite *physical* middle tested at a single active original letter
reverses all actual gates, with their single missing and repeated labels. -/
namespace SaturatedOpposite
open Finset Module SaturatedRows SaturatedLayers SaturatedPencil SaturatedEdge SaturatedPhysical SaturatedRaw SaturatedSigns SaturatedSources
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

theorem fromDelta (f : I → I) (m d : I) (ne : m≠d) (eq : tally f-tally id=atom d-atom m) :
    Direction f m d := by
  have ident (i : I) : SaturatedEdge.multiplicity id i=1 := by
    have r:=tally_count (id : I → I) i;rw [read_one] at r;exact_mod_cast r.symm
  have read (i : I) := congrArg (fun v : Row I => v i) eq
  have m0:=read m;have d2:=read d
  simp [Finsupp.sub_apply,tally_count,ident,atom,ne,ne.symm] at m0 d2
  refine ⟨ne,?_,?_,?_⟩
  · exact m0
  · exact_mod_cast (show (SaturatedEdge.multiplicity f d:ℚ)=2 by linarith)
  · intro i im id
    have v:=read i;simp [Finsupp.sub_apply,tally_count,ident,atom,im,id,im.symm,id.symm] at v
    exact_mod_cast (show (SaturatedEdge.multiplicity f i:ℚ)=1 by linarith)

theorem baseDelta (M : DFA A Q) (e : I → Q) (c : Q → I) (u : List A) (a : A) (base : Function.Injective (ret M e c [a])) :
    test M c a (diff M e u)=tally (ret M e c (u++[a]))-tally id := by
  change push (fun x => c (M.step x a)) (diff M e u)=_
  rw [projected]
  have after : ret M e (fun x => c (M.step x a)) u=ret M e c (u++[a]) := by funext i;simp [ret,row,DFA.evalFrom_of_append]
  rw [after,show (fun x => c (M.step x a)) ∘ e=ret M e c [a] from rfl,bij base]

theorem all (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (P : Package M e c d)
    (v : List A) (vl : v.length≤d) (a : A) (on : active M c a)
    (flip : Direction (ret M e c (v++[a])) (P.dup a on) (P.miss a on)) :
    ∀ b,∀ h : active M c b,Direction (ret M e c (v++[b])) (P.dup b h) (P.miss b h) := by
  obtain ⟨eq,counts⟩:=full M e c onto d dim short late
  have sub : level M e (d-1)≤(push c).ker := (mono M e (Nat.sub_le _ _)).trans eq.le
  have gap : finrank ℚ (level M e (d-1))+1=finrank ℚ (push c).ker := by
    rw [counts _ (Nat.sub_le _ _),ker_size c onto,←dim];omega
  obtain ⟨s,remain⟩:=residual _ _ sub gap (diff M e P.middle) (eq.le (gen M e P.middle P.length.le))
    (first M e c d dp short P a on) _ (eq.le (gen M e v vl))
  have common (b : A) (h : active M c b) :
      test M c b (diff M e v)=s • (atom (P.dup b h)-atom (P.miss b h)) := by
    have z:=previous M e c d dp short b remain
    change test M c b (diff M e v-s • diff M e P.middle)=0 at z
    rw [map_sub,map_smul,sub_eq_zero,output M e c P.middle b (short _ (by simp;omega)) _ _ (P.gate b h)] at z
    exact z
  have neg:=common a on
  rw [output M e c v a (short _ (by simp;omega)) _ _ flip] at neg
  have use:=signed _ _ _ _ (P.gate a on).1 s neg
  have sn : s=(-1) := by
    rcases use with z|p|n
    · exact ((P.gate a on).1 z.2).elim
    · exact ((P.gate a on).1 p.2.1).elim
    · exact n.1
  intro b h;apply fromDelta _ _ _ (P.gate b h).1.symm
  have atb:=common b h
  rw [baseDelta M e c v b (short _ (by simp;omega)),sn,neg_one_smul,neg_sub] at atb
  exact atb

#print axioms all
end SaturatedOpposite
