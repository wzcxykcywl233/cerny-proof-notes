import OrbitCenter
import CoprimeCells

/-! The pivot cut forces a complete hard bipartite graph. Another cut
attaches one of the two remaining cells. The fourth cell only needs an
edge leaving it, so that all labels lie within three of one centre. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem outsideSpread {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U : Finset I}
    (cu : Cell M e c l U) (cost : R+(U.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∉U) (h : Blocked M e T x y) :
    ∀ i∈U, ∃ j∉U, Blocked M e R i j := by
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 x hx i hi
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D x (U.erase i)
    ⟨v,by change (action M e c l).evalFrom x v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have hit : (action M e c l).evalFrom x w=i := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,cellWord cu x hx w⟩)
  have avoid (p : List (Letter α l)) : (action M e c l).evalFrom y p∉U := by
    induction p using List.reverseRecOn with
    | nil => exact hy
    | append_singleton u g ih =>
      rw [DFA.evalFrom_of_append]
      exact fun mem => ih ((cu.2.2.1 g.val g.property _).mp mem)
  have hh:=pushHard entry cost wl h
  rw [hit] at hh
  exact ⟨_,avoid w,hh⟩

set_option maxHeartbeats 1200000 in
theorem fourPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X Y Z W : Finset I) (cx : Cell M e c l X) (cy : Cell M e c l Y)
    (cz : Cell M e c l Z) (cw : Cell M e c l W)
    (all : ∀ i,i∈X ∨ i∈Y ∨ i∈Z ∨ i∈W) (total : X.card+Y.card+Z.card+W.card=11)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (xw : Disjoint X W)
    (yz : Disjoint Y Z) (yw : Disjoint Y W) (zw : Disjoint Z W)
    (P Q' E : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') (p7 : PairIn M 7 E) :
    PairIn M 2 (P+Q'+E+11*(l+1)+Fintype.card Q) := by
  let R:=P+Q'+E
  let T:=R+11*(l+1)
  have rt : R≤T:=Nat.le_add_right _ _
  have paint : OddCycle.Paint M e 8 R:=OddCycle.pull M e _ _ (OddCycle.eightPaint M P Q' E p3 p5 p7)
  have cost (U : Finset I) : R+(U.card-1)*(l+1)≤T := by
    have ub:=U.card_le_univ
    rw [Fintype.card_fin] at ub
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt (fun U u => paint U (by omega)) fail
  obtain ⟨A,B,C,D,ca,cb,cc,cd,cover,cop,bound,⟨x,hx,y,hy,h⟩,_,ac,_,bc,_,_⟩:=
    fourCross M e c l X Y Z W cx cy cz cw all total xy xz xw yz yw zw (Blocked M e T) cross
  have ab (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
    obtain ⟨w,wl,wx,wy⟩:=productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
    have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) wl h
    rw [wx,wy] at p
    exact p
  have leaves (U : Finset I) (cu : Cell M e c l U) :
      ∀ i∈U,∃ j∉U,Blocked M e R i j := by
    obtain ⟨u,hu,v,hv,d⟩:=cross U cu.1 cu.2.1
    exact outsideSpread entry cu (cost U) hu hv d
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
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cc ca (cost C) hc ha d.rev) (leaves D cd)
    · exact attachLeaves B A D C cb.1 ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (ab i hi j hj).rev) (spread entry cd ca (cost D) hd ha d.rev) (leaves C cc)
    · exact attachLeaves A B C D ca.1 cb.1 cover ab
        (spread entry cc cb (cost C) hc hb d.rev) (leaves D cd)
    · exact attachLeaves A B D C ca.1 cb.1 (fun i => by have := cover i;tauto) ab
        (spread entry cd cb (cost D) hd hb d.rev) (leaves C cc)
  obtain ⟨t,near⟩:=center
  exact fail (relax (centerCost M hs reach a e c onto entry R paint t near)
    (Nat.add_le_add_right rt _))

#print axioms outsideSpread
#print axioms fourPrice
end LongReturns.Window55
