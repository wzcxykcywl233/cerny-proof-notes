import FourPair

/-! Seven short returns propagate a hard cross-edge to at least
eight pairs whenever the product orbit has size at least eight. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

theorem eightEdges {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (cop : Nat.Coprime U.card V.card)
    (size : 8≤U.card*V.card) (cost : R+7*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    8≤((U ×ˢ V).filter fun z => Blocked M e R z.1 z.2).card := by
  let D:=action M e c l
  let A : DFA (Letter α l) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(x,y),Set.univ⟩
  let E:=(U ×ˢ V).filter fun z => Blocked M e R z.1 z.2
  have act (w : List (Letter α l)) :
      A.evalFrom (x,y) w=(D.evalFrom x w,D.evalFrom y w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih]
      rfl
  change 8≤E.card
  by_contra! few
  have missing : ¬(U ×ˢ V)⊆E := by
    intro sub
    have le:=card_le_card sub
    rw [card_product] at le
    omega
  obtain ⟨⟨i,j⟩,ij,off⟩:=not_subset.mp missing
  obtain ⟨iu,jv⟩:=mem_product.mp ij
  obtain ⟨v,_,vx,vy⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 x hx y hy i iu j jv
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit A (x,y) E ⟨v,by rw [act,vx,vy];exact off⟩
  rw [act] at out
  exact out (mem_filter.mpr ⟨mem_product.mpr ⟨cellWord cu x hx w,cellWord cv y hy w⟩,
    pushHard entry cost (show w.length≤7 by omega) h⟩)

theorem sumRows {M : DFA α Q} {e : I→Q} (R : ℕ) (U V : Finset I) :
    ((U ×ˢ V).filter fun z => Blocked M e R z.1 z.2).card =
      ∑ x∈U,(V.filter (Blocked M e R x)).card := by
  rw [card_eq_sum_ones,sum_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_eq_sum_ones,sum_filter]

theorem threeNear {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (us : U.card=3) (vs : V.card=4)
    (cost : R+7*(l+1)≤T) {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    ∃ i∈U,3≤(V.filter (Blocked M e R i)).card := by
  have b:=eightEdges entry perm cu cv (by rw [us,vs];decide) (by rw [us,vs];decide)
    cost hx hy h
  rw [sumRows] at b
  by_contra! fail
  have le : (∑ i∈U,(V.filter (Blocked M e R i)).card)≤∑ _i∈U,(2:ℕ) :=
    sum_le_sum fun i hi => Nat.le_of_lt_succ (fail i hi)
  rw [sum_const,smul_eq_mul,us] at le
  omega

#print axioms eightEdges
#print axioms threeNear
end LongReturns.Window55
