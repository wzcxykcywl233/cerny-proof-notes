import SaturatedDirected
import SaturatedReset

/-! The true physical reset route for the transitive saturated branch,
and for the weaker condition of a strongly connected full directed
seed orbit. Every control is a positive original input word. -/
namespace SaturatedSingle
open Finset DirectedComponents DirectedPlateau SaturatedRows SaturatedPhysical SaturatedRaw SaturatedEdge SaturatedSeparation SaturatedShortCut SaturatedDirected
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem fromOrbit (M : DFA A Q) (v : List A) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤ d → Function.Injective (ret M (fun i : Core M v => i.val) (label M v) w))
    (P : Package M Subtype.val (label M v) d)
    (connected : Strong (anywhere (generator M Subtype.val (label M v)) (seeds M P))) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤ v.length+((img M v).card-1)*(d+1+v.length+(2*(img M v).card-2)*(v.length+1)) := by
  classical
  let R:=Core M v
  let e (i : R):=i.val
  let c:=label M v
  let g:=generator M e c
  let L:=d+1+v.length+(2*(img M v).card-2)*(v.length+1)
  have rc : Fintype.card R=(img M v).card:=Fintype.card_coe _
  suffices goal : ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤ v.length+(Fintype.card R-1)*L by simpa only [rc] using goal
  apply SaturatedReset.route (I:=R) M e v (fun q => ⟨label M v q,rfl⟩) L (label M v M.start)
  intro S sn proper
  obtain ⟨i,j,seed,w,wl,outside,inside⟩:=DirectedGrowth.cut g (seeds M P) (injective M e c d dp short) connected S sn proper
  obtain ⟨a,h,rfl,rfl⟩:=seed
  let p : Equiv.Perm R:=Equiv.ofBijective (fun i => walk g i w)
    ((Finite.injective_iff_bijective).mp (wordInj g (injective M e c d dp short) w))
  let T:=S.image p.symm
  have tc : T.card=S.card := card_image_of_injective _ p.symm.injective
  have memT (i : R) : i∈T ↔ p i∈S := by
    constructor
    · intro hi;obtain ⟨j,sj,rfl⟩:=mem_image.mp hi;simpa using sj
    · intro hi;exact mem_image.mpr ⟨p i,hi,p.symm_apply_apply i⟩
  let gate:=ret M e c (P.middle++[a])
  let U:=univ.filter (fun i : R => gate i∈T)
  have uc : U.card=S.card+1 :=
    (gain _ _ _ (P.gate a h) T ((memT _).mpr inside) (fun bad => outside ((memT _).mp bad))).trans (by rw [tc])
  have cheap := (size v w).trans (Nat.mul_le_mul_right (v.length+1) wl)
  rw [rc] at cheap
  refine ⟨U,by omega,((P.middle++[a])++v)++spelling v w,by dsimp only [L];simp only [List.length_append,List.length_singleton,P.length];omega,?_⟩
  intro i hi
  have hit : p (gate i)∈S := (memT _).mp (mem_filter.mp hi).2
  exact ⟨p (gate i),hit,by rw [DFA.evalFrom_of_append,←returns,real];rfl⟩

theorem raw (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A) (d : ℕ)
    (r2 : 2≤(img M v).card) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤ d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v)))
    (trans : ∀ i j : Core M v,∃ w : List (Option A),M.evalFrom i.val (spelling v w)=j.val) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤ v.length+((img M v).card-1)*(d+1+v.length+(2*(img M v).card-2)*(v.length+1)) := by
  classical
  obtain ⟨P⟩:=SaturatedRaw.raw M hs v d r2 dp dim short
  have ss (w : List A) (wl : w.length≤ d) : Function.Injective (ret M (fun i : Core M v => i.val) (label M v) w) := by
    intro i j eq;apply short w wl
    exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))
  apply fromOrbit M v d dp ss P
  apply transitive M Subtype.val (label M v) d dp ss P
  intro i j;obtain ⟨w,hit⟩:=trans i j;exact ⟨w,Subtype.ext ((real _ _ _ _).symm.trans hit)⟩

#print axioms fromOrbit
#print axioms raw
end SaturatedSingle
