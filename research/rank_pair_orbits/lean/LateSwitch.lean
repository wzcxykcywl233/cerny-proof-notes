import BallCuts

/-! If a one-hole set remains closed longer than a compatible cut,
charge both parts up to the cut radius and keep growing their union. -/
namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
private theorem extendBall (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (l k : ℕ) (lk : l≤k) (X : Finset I) (xn : X.Nonempty)
    (proper : ball M e X k≠univ) :
    (ball M e X l).card+(k-l)≤(ball M e X k).card := by
  have bn : (ball M e X l).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  apply short_ball M reach (ball M e X l) _ bn proper
  intro q hq u ul
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
  exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w++u,by simp;omega,DFA.evalFrom_of_append _ _ _ _⟩

omit [Fintype I] in
private theorem pieces (M : DFA α Q) (e : I→Q) (k : ℕ) (A B X : Finset I)
    (un : A∪B=X) (dis : Disjoint (ball M e A k) (ball M e B k)) :
    (ball M e A k).card+(ball M e B k).card=(ball M e X k).card := by
  rw [←card_union_of_disjoint dis]
  congr 1
  ext q
  rw [mem_union,ball_mem,ball_mem,ball_mem,←un]
  constructor
  · rintro (⟨i,h,w⟩|⟨i,h,w⟩)
    · exact ⟨i,mem_union.mpr (.inl h),w⟩
    exact ⟨i,mem_union.mpr (.inr h),w⟩
  rintro ⟨i,h,w⟩
  rcases mem_union.mp h with x|y
  · exact Or.inl ⟨i,x,w⟩
  exact Or.inr ⟨i,y,w⟩

set_option maxHeartbeats 1200000 in
theorem lateSwitch (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (onto : Function.Surjective c)
    (size : Fintype.card Q=74) (mass : 35≤(ball M e univ 6).card)
    (x y : Fin 11) (ne : x≠y)
    (fx : ∀ w : List α,w.length≤6 → ret M e c w x=x)
    (closed : ∀ i∈(univ.erase x),∀ w : List α,w.length≤39 → ret M e c w i∈univ.erase x)
    (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U)
    (ui : Invar M e c 22 U) : False := by
  let X:=univ.erase x
  let A:=X∩U
  let B:=X\U
  have nx : X.Nonempty:=⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
  have na : A.Nonempty := by
    obtain ⟨i,h⟩:=un
    by_cases eq : i=x
    · exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,same.mp (eq ▸ h)⟩⟩
    exact ⟨i,mem_inter.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,h⟩⟩
  have nb : B.Nonempty := by
    obtain ⟨i,h⟩ : ∃ i,i∉U := by by_contra! all;exact up (eq_univ_of_forall all)
    by_cases eq : i=x
    · exact ⟨y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mt same.mpr (eq ▸ h)⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,h⟩⟩
  have sum (k : ℕ) (kl : k≤22) :
      (ball M e A k).card+(ball M e B k).card=(ball M e X k).card := by
    apply pieces M e k A B X
    · ext i
      simp only [A,B,mem_union,mem_inter,mem_sdiff]
      tauto
    apply disjoint_left.mpr
    intro q ha hb
    obtain ⟨i,hi,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp ha
    obtain ⟨j,hj,v,vl,vj⟩:=(ball_mem _ _ _ _ _).mp hb
    have cin : c q∈U := wi ▸ (ui w (wl.trans kl) i).mpr (mem_inter.mp hi).2
    rw [←vj] at cin
    exact (mem_sdiff.mp hj).2 ((ui v (vl.trans kl) j).mp cin)
  have proper (S : Finset (Fin 11)) (sub : S⊆X) (k : ℕ) (kl : k≤39) :
      ball M e S k≠univ := by
    obtain ⟨q,cq⟩:=onto x
    intro all
    obtain ⟨i,h,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp (show q∈ball M e S k from all ▸ mem_univ _)
    exact (mem_erase.mp (closed i (sub h) w (wl.trans kl))).1 ((congrArg c wi).trans cq)
  have ga:=extendBall M reach e 6 22 (by decide) A na (proper _ inter_subset_left _ (by decide))
  have gb:=extendBall M reach e 6 22 (by decide) B nb (proper _ sdiff_subset _ (by decide))
  have gx:=extendBall M reach e 22 39 (by decide) X nx (proper _ Subset.rfl _ le_rfl)
  have sx:=sum 6 (by decide)
  have sy:=sum 22 le_rfl
  have dis (k : ℕ) (kl : k≤39) : Disjoint (ball M e {x} 6) (ball M e X k) := by
    apply disjoint_left.mpr
    intro q hx hv
    obtain ⟨i,hi,w,wl,wi⟩:=(ball_mem _ _ _ _ _).mp hx
    obtain ⟨j,hj,v,vl,vj⟩:=(ball_mem _ _ _ _ _).mp hv
    rw [mem_singleton.mp hi] at wi
    exact (mem_erase.mp (closed j hj v (vl.trans kl))).1
      ((congrArg c (vj.trans wi.symm)).trans (fx w wl))
  have all:=pieces M e 6 {x} X univ (by ext i;simp [X]) (dis _ (by decide))
  have cap:=(ball M e {x} 6 ∪ ball M e X 39).card_le_univ
  rw [card_union_of_disjoint (dis _ le_rfl)] at cap
  omega

#print axioms lateSwitch
end LongReturns.SplitWindow
