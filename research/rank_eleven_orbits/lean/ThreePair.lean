import TriangleCuts
import ThreeCells

/-! A connected hard graph on three orbits. An edge or a two-edge walk
between coprime orbits can be moved to every pair of endpoints. At a
smaller budget any two vertices intended to have the same colour then
admit an even walk of length at most four. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem cellStep {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (g : Letter α l) :
    (action M e c l).step x g∈V :=
  (cv.2.2.1 g.val g.property x).mpr hx

omit [Fintype Q] [DecidableEq Q] in
theorem cellWord {M : DFA α Q} {e : I→Q} {c : Q→I} {l : ℕ} {V : Finset I}
    (cv : Cell M e c l V) (x : I) (hx : x∈V) (w : List (Letter α l)) :
    (action M e c l).evalFrom x w∈V := by
  induction w using List.reverseRecOn with
  | nil => exact hx
  | append_singleton w g ih =>
    rw [DFA.evalFrom_of_append]
    exact cellStep cv _ ih g

omit [Fintype Q] [DecidableEq Q] in
theorem pushHard {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l N R T : ℕ}
    (cost : R+N*(l+1)≤T) {w : List (Letter α l)} (len : w.length≤N)
    {i j : I} (h : Blocked M e T i j) :
    Blocked M e R ((action M e c l).evalFrom i w) ((action M e c l).evalFrom j w) :=
  fun cheap => h (inc (pullEdge M a e c entry l w R i j cheap)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (l+1) len) R).trans cost))

omit [Fintype Q] [DecidableEq Q] in
theorem spread {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (cu : Cell M e c l U) (cv : Cell M e c l V)
    (cost : R+(U.card-1)*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    ∀ i∈U, ∃ j∈V, Blocked M e R i j := by
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 x hx i hi
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D x (U.erase i)
    ⟨v,by change (action M e c l).evalFrom x v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have hit : (action M e c l).evalFrom x w=i := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,cellWord cu x hx w⟩)
  have hh:=pushHard entry cost wl h
  rw [hit] at hh
  exact ⟨_,cellWord cv y hy w,hh⟩

set_option maxHeartbeats 1200000 in
theorem triPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (bound : A.card*B.card+C.card≤18) (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') :
    PairIn M 2 (P+Q'+16*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let S:=R+(A.card*B.card-1)*(l+1)
  let T:=R+16*(l+1)
  have cp:=card_pos.mpr cc.1
  have dp:=Nat.mul_pos (card_pos.mpr ca.1) (card_pos.mpr cb.1)
  have st : S+(C.card-1)*(l+1)≤T := by
    unfold S T
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have rs : R≤S:=Nat.le_add_right _ _
  have rt : R≤T:=by omega
  have tt : S≤T:=by omega
  have ct : R+(C.card-1)*(l+1)≤T:=(Nat.add_le_add_right rs _).trans st
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  by_cases hit : ∃ x∈A,∃ y∈B,Blocked M e T x y
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
      obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
      have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from tt) wl ed
      rw [wx,wy] at p
      exact p
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint A B C cb.1 cover all ca' ca.1
      exact fail (relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint B A C ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (all i hi j hj).rev) cb' cb.1
      exact fail (relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h
  have low (x : I) (hx : x∈A) (y : I) (hy : y∈B) : Cheap M T (e x) (e y) := by
    by_contra no
    exact hit ⟨x,hx,y,hy,no⟩
  have ca' : ∀ z∈C,∃ i∈A,Blocked M e S z i := by
    obtain ⟨x,hx,z,hz,h⟩:=cross A ca.1 ca.2.1
    rcases cover z with az|bz|cz
    · exact (hz az).elim
    · exact (h (low _ hx _ bz)).elim
    · exact spread entry cc ca st cz hx h.rev
  have cb' : ∀ z∈C,∃ j∈B,Blocked M e S z j := by
    obtain ⟨y,hy,z,hz,h⟩:=cross B cb.1 cb.2.1
    rcases cover z with az|bz|cz
    · exact (h (low _ az _ hy).symm).elim
    · exact (hz bz).elim
    · exact spread entry cc cb st cz hy h.rev
  obtain ⟨z,hz⟩:=cc.1
  obtain ⟨x,hx,zx⟩:=ca' z hz
  obtain ⟨y,hy,zy⟩:=cb' z hz
  have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) :
      ∃ u, Blocked M e R i u ∧ Blocked M e R u j := by
    obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
    have fee : R+(A.card*B.card-1)*(l+1)≤S:=le_rfl
    have p:=pushHard entry fee wl zx.rev
    have q:=pushHard entry fee wl zy
    rw [wx] at p
    rw [wy] at q
    exact ⟨_,p,q⟩
  obtain ⟨left,right⟩:=indirectCliques rt paint A B C ca.1 cb.1 cover all
    (fun i hi => by obtain ⟨j,hj,h⟩:=ca' i hi;exact ⟨j,hj,h.down rs⟩)
    (fun i hi => by obtain ⟨j,hj,h⟩:=cb' i hi;exact ⟨j,hj,h.down rs⟩) low
  exact fail (finishCut M hs reach a e c onto entry T C left right)

#print axioms spread
#print axioms triPrice
end LongReturns.Window55
