import CheapOrbitPools
import ClosedFibreRoute

/-! A clean cheap orbit, read directly on the original reset-candidate
image, pays a real synchronizing word at rank times ambient size, with
no assumption on where the first singular return occurs. -/
namespace CheapOrbitPaid
open Finset SaturatedRows SaturatedRaw SaturatedShortCut SaturatedSources CheapOrbitPools
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem raw (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A)
    (base : Function.Bijective (label M v ∘ (Subtype.val : Core M v → Q)))
    (singles : ∀ a : A,Function.Bijective (ret M (fun i : Core M v => i.val) (label M v) [a]))
    (z : Core M v)
    (clean : ∀ i : Core M v,name (generator M Subtype.val (label M v)) i=name (generator M Subtype.val (label M v)) z →
      i∉ambiguous M Subtype.val (label M v) base) :
    ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤2*v.length+((img M v).card-1)*
      (Fintype.card Q-(univ.filter (fun q => label M v q=z)).card) := by
  classical
  let R:=Core M v
  let e : R → Q:=Subtype.val
  let c:=label M v
  let f:=name (generator M e c)
  let p (a : A):=control M e c base a (singles a)
  let F:=univ.filter (fun q : Q => c q=z)
  have mem (q : Q) : q∈F ↔ c q=z := by simp [F]
  obtain ⟨x,xz⟩:=onto M v z
  have small (i : R) (hi : f i=f z) : i=z :=
    singleton M hs e c (onto M v) base p (fun a => correct M e c base a (singles a)) f
      (preserves M e c base singles) (f z) clean i z hi rfl
  have closed (q : Q) (qf : q∈F) (w : List A) : M.evalFrom q w∈F := by
    apply (mem _).mpr
    obtain ⟨_,st⟩:=follows M e c base p (fun a => correct M e c base a (singles a)) f
      (preserves M e c base singles) (f z) clean w
    exact small _ (st q (congrArg f ((mem q).mp qf))).2
  obtain ⟨u,y,reset⟩:=hs
  have reach (q : Q) : ∃ w : List A,M.evalFrom q w∈F := by
    have h:=closed x ((mem x).mpr xz) u
    exact ⟨u,(reset q).symm ▸ ((reset x) ▸ h)⟩
  exact ClosedFibreRoute.raw M v F z.val ⟨x,(mem _).mpr xz⟩ closed (fun q h => congrArg Subtype.val ((mem q).mp h)) reach

#print axioms raw
end CheapOrbitPaid
