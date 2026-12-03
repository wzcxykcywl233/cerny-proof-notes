import AnchorPacketRaw
import SaturatedRaw
/-! Original-table endpoint. The reference packet for each batch is
computed from the observed multiplicities of one actual word plus its
one marker. Its total mass is therefore automatically r+1. -/
namespace AnchorPacketTable
open Finset AnchorPackets SaturatedRaw
open scoped Classical
variable {A Q K I : Type*} [Fintype Q] [DecidableEq Q] [Fintype K]
variable {Z : K → Type*} [∀k,Fintype (Z k)]

def reference [Fintype I] [DecidableEq I] (f : I → I) (p : I) (x : I) :=
    (univ.filter (fun i => f i=x)).card + if p=x then 1 else 0

theorem total [Fintype I] [DecidableEq I] (f : I → I) (p : I) :
    capacity (reference f p) univ=Fintype.card I+1:=by
  have eq:=actual (f:=f) (p:=p) (n:=reference f p) (fun _ => rfl) univ
  simpa [pull] using eq.symm

def transition (M : DFA A Q) (v w : List A) (stay : ∀x : Core M v,M.evalFrom x.val w∈img M v)
    (x : Core M v) : Core M v:=⟨_,stay x⟩

theorem route (M : DFA A Q) (v : List A) (w : ∀k,Z k → List A) (L : ℕ)
    (short : ∀k z,(w k z).length≤L) (stay : ∀k z (x : Core M v),M.evalFrom x.val (w k z)∈img M v)
    (pick : ∀k,Z k) (pin : ∀k,Z k → Core M v) (mix : K → ℚ) (ν : ∀k,Z k → ℚ)
    (mixPos : ∀k,0≤ mix k) (mixOne : ∑k : K,mix k=1) (νpos : ∀k z,0≤ν k z)
    (packets : let f:=fun k z => transition M v (w k z) (stay k z)
               ∀k z,marked (f k z) (pin k z) (reference (f k (pick k)) (pin k (pick k))))
    (cuts : let f:=fun k z => transition M v (w k z) (stay k z)
            let n:=fun k => reference (f k (pick k)) (pin k (pick k))
            AnchorPacketRaw.positiveCuts n mix f pin ν) :
    ∃parts : List (List A),parts.length≤(img M v).card-1 ∧ (∀s∈parts,∃k z,w k z=s) ∧
      M.IsSynchronizingWord (v++parts.flatten) ∧ (v++parts.flatten).length≤v.length+((img M v).card-1)*L:=by
  classical
  letI (k : K) : Nonempty (Z k):=⟨pick k⟩
  let f:=fun k z => transition M v (w k z) (stay k z)
  let n:=fun k => reference (f k (pick k)) (pin k (pick k))
  have done:=AnchorPacketRaw.route n mix f pin ν M (Subtype.val : Core M v → Q) v
    (fun q => ⟨label M v q,rfl⟩) w L (fun k z => ⟨short k z,fun _ => rfl⟩)
    mixPos mixOne (fun k => total _ _) packets νpos cuts
  simpa only [Fintype.card_coe] using done

#print axioms route
end AnchorPacketTable
