import SaturatedTrap
import AbsorbingRoute

/-! Physical reset theorem for all non-strongly-connected saturated
automata, with an explicit rank-dependent cost on the original alphabet. -/
namespace SaturatedTransient
open Finset SaturatedRows SaturatedLayers SaturatedRaw
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem raw (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A) (d : ℕ)
    (r2 : 2≤(img M v).card) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v)))
    (transient : ¬∀ x y : Q,∃ u : List A,M.evalFrom x u=y) :
    ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤v.length+((img M v).card-1)*(Fintype.card Q-1) := by
  classical
  let R:=Core M v
  let e : R → Q:=Subtype.val
  let c:=label M v
  have rc : Fintype.card R=(img M v).card:=Fintype.card_coe _
  have ss (w : List A) (wl : w.length≤d) : Function.Injective (ret M e c w) := by
    intro i j eq;apply short w wl
    exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))
  obtain ⟨u,z,reset⟩:=hs
  have nt : Nontrivial R:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,ne⟩:=exists_pair_ne R
  have fails : ¬Function.Injective (ret M e c u) := by
    intro f;apply ne;apply f;simp only [ret,row,reset]
  have complete:=(full M e c (onto M v) d (by omega) ss ⟨u,fails⟩).1
  let C:=univ.filter (fun q => ∃ s : List A,M.evalFrom z s=q)
  have mem (q : Q) : q∈C ↔ ∃ s : List A,M.evalFrom z s=q := by simp [C]
  have zc : z∈C:=(mem z).mpr ⟨[],rfl⟩
  have closed (q : Q) (qc : q∈C) (w : List A) : M.evalFrom q w∈C := by
    obtain ⟨s,rfl⟩:=(mem q).mp qc
    exact (mem _).mpr ⟨s++w,DFA.evalFrom_of_append ..⟩
  have proper : C≠univ := by
    intro all;apply transient;intro x y
    obtain ⟨s,hit⟩:=(mem y).mp (all ▸ mem_univ y)
    exact ⟨u++s,by rw [DFA.evalFrom_of_append,reset,hit]⟩
  have single:=SaturatedTrap.singleton M v d dp dim ss complete C proper closed u z reset zc
  exact AbsorbingRoute.raw M v z (fun w => single _ (closed _ zc w)) (fun q => ⟨u,reset q⟩)

#print axioms raw
end SaturatedTransient
