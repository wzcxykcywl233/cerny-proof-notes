import CollapseEdge

/-! Every row of the coprime product contains a target when the
second orbit has a blocked pair. The path may stop at any target. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc)
variable {α Q : Type} [DecidableEq Q]

private theorem sizeBound (p q : ℕ) (sum : p+q=9) : p*q-p≤16 := by
  have b : p≤9:=by omega
  rw [show q=9-p by omega]
  interval_cases p <;> decide

set_option maxHeartbeats 1400000 in
theorem crossBound {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {U V : Finset I} (cu : Cell M e c k U) (cv : Cell M e c k V)
    (cop : Nat.Coprime U.card V.card) (sum : U.card+V.card=9)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+16*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈V,Blocked M e T i j) :
    Clique M e T V := by
  classical
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro x hx y hy
  by_contra no
  let f (z : I):=if Cheap M P (e z) (e x) then x else y
  have target (z : I) : f z∈V ∧ Cheap M P (e z) (e (f z)) := by
    by_cases h : Cheap M P (e z) (e x)
    · rw [show f z=x from if_pos h]
      exact ⟨hx,h⟩
    rw [show f z=y from if_neg h]
    refine ⟨hy,?_⟩
    by_contra h'
    have bx : Blocked M e P x z:=fun e => h e.symm
    have by' : Blocked M e P y z:=fun e => h' e.symm
    exact no (inc (common p3 bx by') (by omega))
  let K:=U.image (fun z => (z,f z))
  have sub : K⊆U ×ˢ V := by
    intro b hb
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hb
    exact mem_product.mpr ⟨hz,(target z).1⟩
  have kc : K.card=U.card:=card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
  let D:=action M e c k
  let A : DFA (Letter α k) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(i,j),Set.univ⟩
  have forms (w : List (Letter α k)) : A.evalFrom (i,j) w=(D.evalFrom i w,D.evalFrom j w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih];rfl
  obtain ⟨v,_,vi,vj⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 i hi j hj i hi (f i) (target i).1
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit A (i,j) ((U ×ˢ V) \ K)
    ⟨v,by rw [forms,vi,vj];exact fun bad => (mem_sdiff.mp bad).2 (mem_image_of_mem _ hi)⟩
  rw [card_sdiff_of_subset sub,card_product,kc] at wl
  rw [forms] at out
  have mem : (D.evalFrom i w,D.evalFrom j w)∈K := by
    by_contra h
    exact out (mem_sdiff.mpr ⟨mem_product.mpr ⟨cellWord cu i hi w,cellWord cv j hj w⟩,h⟩)
  obtain ⟨z,_,eq⟩:=mem_image.mp mem
  obtain ⟨zi,zj⟩:=Prod.mk.inj eq
  apply pushHard entry cost (wl.trans (sizeBound _ _ sum)) ed
  change Cheap M P (e (D.evalFrom i w)) (e (D.evalFrom j w))
  rw [←zi,←zj]
  exact (target z).2

#print axioms crossBound
end LongReturns.Window57
