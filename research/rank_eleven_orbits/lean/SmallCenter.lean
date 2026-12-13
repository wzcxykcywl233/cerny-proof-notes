import FourPair

/-! When the selected high-price edge has at most eight possible positions,
transport it to the full product and attach the last two cells. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

set_option maxHeartbeats 1000000 in
theorem pivotSmall {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cop : Nat.Coprime A.card B.card) (bound : A.card*B.card≤8)
    (sc : C.card≤8) (sd : D.card≤8)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ac : Disjoint A C) (bc : Disjoint B C)
    (cap : R+7*(l+1)≤T)
    (cross : ∀ U : Finset I,U.Nonempty → U≠univ → ∃ i∈U,∃ j∉U,Blocked M e T i j)
    (hit : ∃ i∈A,∃ j∈B,Blocked M e T i j) :
    ∃ t,∀ i,WithinThree M e R t i := by
  obtain ⟨x,hx,y,hy,h⟩:=hit
  have cost (U : Finset I) (ub : U.card≤8) : R+(U.card-1)*(l+1)≤T :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans cap
  have ab (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
    obtain ⟨w,wl,wx,wy⟩:=productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
    have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans cap) wl h
    rw [wx,wy] at p
    exact p
  have leaves (U : Finset I) (cu : Cell M e c l U) (ub : U.card≤8) :
      ∀ i∈U,∃ j∉U,Blocked M e R i j := by
    obtain ⟨u,hu,v,hv,d⟩:=cross U cu.1 cu.2.1
    exact outsideSpread entry cu (cost U ub) hu hv d
  have proper : A∪B≠univ := by
    obtain ⟨t,ht⟩:=cc.1
    intro eq
    rcases mem_union.mp (show t∈A∪B from eq ▸ mem_univ _) with u|v
    · exact disjoint_left.mp ac u ht
    · exact disjoint_left.mp bc v ht
  obtain ⟨u,hu,v,hv,d⟩:=cross (A∪B) ⟨x,mem_union_left _ hx⟩ proper
  have alt : v∈C ∨ v∈D := by
    have q:=cover v
    simp only [mem_union] at hv
    tauto
  have center : ∃ t,∀ i,WithinThree M e R t i := by
    rcases mem_union.mp hu with ha|hb <;> rcases alt with hc|hd
    · exact attachLeaves B A C D cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cc ca (cost C sc) hc ha d.rev) (leaves D cd sd)
    · exact attachLeaves B A D C cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cd ca (cost D sd) hd ha d.rev) (leaves C cc sc)
    · exact attachLeaves A B C D ca.1 cb.1 cover ab
        (spread entry cc cb (cost C sc) hc hb d.rev) (leaves D cd sd)
    · exact attachLeaves A B D C ca.1 cb.1 (fun i => by have := cover i;tauto) ab
        (spread entry cd cb (cost D sd) hd hb d.rev) (leaves C cc sc)
  exact center

#print axioms pivotSmall
end LongReturns.Window55
