import CrossBound
import HajnalEscape

/-! The blocked graph inside the second orbit is propagated by
inverse permutations. Its independent sets at the lower price occupy
at most half that orbit, uniformly in the first coordinate. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 CommonCore
open SplitWindow (inc)
variable {α Q : Type} [DecidableEq Q]

private theorem tenSize (p q : ℕ) (sum : p+q=9) : p*(q/2)≤10 := by
  have b : p≤9:=by omega
  rw [show q=9-p by omega]
  interval_cases p <;> decide

omit [DecidableEq Q] in
private theorem reverseExit {M : DFA α Q} {e : I→Q} {c : Q→I} {k : ℕ}
    {V : Finset I} (cv : Cell M e c k V)
    (W : Finset V) (pos : W.Nonempty) (proper : W≠univ) :
    ∃ (g : Letter α k) (i : V),i∉W ∧
      (⟨(action M e c k).step i.val g,cellStep cv _ i.property g⟩:V)∈W := by
  obtain ⟨i,_,off⟩:=not_subset.mp (show ¬univ⊆W from
    fun f => proper (Subset.antisymm (subset_univ _) f))
  obtain ⟨j,hj⟩:=pos
  obtain ⟨w,eq⟩:=cv.2.2.2 _ i.property _ j.property
  by_contra! all
  have no (u : List (Letter α k)) :
      (⟨(action M e c k).evalFrom i.val u,cellWord cv _ i.property u⟩:V)∉W := by
    induction u using List.reverseRecOn with
    | nil => exact off
    | append_singleton w g ih =>
      have h:=all g ⟨_,cellWord cv _ i.property w⟩ ih
      exact (show (⟨(action M e c k).evalFrom i.val (w++[g]),cellWord cv _ i.property _⟩:V)=
        ⟨_,cellStep cv _ (cellWord cv _ i.property w) g⟩ from
          Subtype.ext (by simp only [DFA.evalFrom_of_append];rfl)).symm ▸ h
  apply no w
  rwa [show (⟨_,cellWord cv _ i.property w⟩:V)=j from Subtype.ext eq]

set_option maxHeartbeats 1700000 in
private theorem halfRow {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {V : Finset I} (cv : Cell M e c k V) (size : V.card≤8)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+10*(k+1)≤T)
    {x y : I} (hx : x∈V) (hy : y∈V) (no : Blocked M e T x y)
    (z : I) (X : Finset V) (bad : ∀ t∈X,Blocked M e P z t.val) :
    X.card≤V.card/2 := by
  let R (m : ℕ) (i j : V):= i=j ∨
    ∀ d : ℕ,d+m*(k+1)≤T → Blocked M e d i.val j.val
  have refl (m : ℕ) (i : V) : R m i i:=Or.inl rfl
  have more (m n : ℕ) (le : m≤n) (i j : V) (h : R m i j) : R n i j:=by
    exact h.imp_right (fun b d dc => b d
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans dc))
  have start : ∃ x y,x≠y ∧ R 0 x y := by
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_,Or.inr ?_⟩
    · intro eq
      have h : x=y:=congrArg Subtype.val eq
      exact no (by rw [h];exact Cheap.refl _ _ _)
    exact fun d dc h => no (inc h (by omega))
  have shift : PushLayer R := by
    intro m W pos proper
    obtain ⟨g,i,off,inside⟩:=reverseExit cv W pos proper
    let f (t : V) : V := ⟨_,cellStep cv _ t.property g⟩
    have inj : Function.Injective f := by
      intro a b eq
      exact Subtype.ext (perm g.val g.property (congrArg Subtype.val eq))
    let F:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨F.symm,F i,inside,by simpa using off,fun _ eq => F.symm.injective eq,?_⟩
    intro u v edge
    rcases edge with eq|b
    · exact Or.inl (F.symm.injective eq)
    right
    intro d dc
    have h:=b (d+1*(k+1)) (by rw [Nat.add_mul] at dc;omega)
    have hard:=pushHard entry (R:=d) (N:=1) le_rfl (w:=[g]) le_rfl h
    change Blocked M e d (F (F.symm u)).val (F (F.symm v)).val at hard
    simpa using hard
  let h:=(V.card-1)/2
  have vc : Fintype.card V=V.card:=Fintype.card_coe _
  have vp:=card_pos.mpr cv.1
  have small : 2*h<Fintype.card V:=by dsimp [h];omega
  have pay : layers h≤10 := by
    have b : h≤3:=by dsimp [h];omega
    interval_cases h <;> decide
  have ind : Independent (R (layers h)) X := by
    intro i hi j hj ne edge
    have left : Blocked M e P i.val z:=fun c => bad i hi c.symm
    have right : Blocked M e P j.val z:=fun c => bad j hj c.symm
    exact (edge.resolve_left ne) P
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ pay) _).trans cost)
      (common p3 left right)
  have b:=hajnalEscape R refl more shift start h small X ind
  dsimp [h] at b
  omega

set_option maxHeartbeats 1400000 in
theorem tenAcross {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {U V : Finset I} (cu : Cell M e c k U) (cv : Cell M e c k V)
    (cop : Nat.Coprime U.card V.card) (sum : U.card+V.card=9)
    {P T : ℕ} (p3 : PairIn M 3 P) (cost : P+10*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈V,Blocked M e T i j) :
    Clique M e T V := by
  classical
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro x hx y hy
  by_contra no
  let K:=(U ×ˢ V).filter (fun p => Blocked M e P p.1 p.2)
  have sub : K⊆U ×ˢ V:=filter_subset _ _
  have row (z : I) : (K.filter (fun p => p.1=z)).card≤V.card/2 := by
    let X:=univ.filter (fun t : V => Blocked M e P z t.val)
    have ub:=halfRow entry perm cv (by have :=card_pos.mpr cu.1;omega) p3 cost hx hy no z X
      (fun t ht => (mem_filter.mp ht).2)
    have low : K.filter (fun p => p.1=z)⊆X.image (fun t : V => (z,t.val)) := by
      rintro ⟨r,s⟩ mem
      obtain ⟨hm,eq⟩:=mem_filter.mp mem
      change r=z at eq
      subst r
      obtain ⟨sv,h⟩:=mem_filter.mp hm
      exact mem_image.mpr ⟨⟨s,(mem_product.mp sv).2⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    exact (card_le_card low).trans (card_image_le.trans ub)
  have kc : K.card≤10 := by
    rw [card_eq_sum_card_fiberwise (s:=K) (t:=U) (f:=Prod.fst)
      (fun z hz => (mem_product.mp (sub hz)).1)]
    have c:=sum_le_sum (s:=U) (fun z (_:z∈U) => row z)
    simp only [sum_const,nsmul_eq_mul] at c
    exact c.trans (tenSize _ _ sum)
  have toV : ∃ r∈V,Cheap M P (e i) (e r) := by
    by_contra! off
    have l : Blocked M e P x i:=fun c => off x hx c.symm
    have r : Blocked M e P y i:=fun c => off y hy c.symm
    exact no (inc (common p3 l r) (by omega))
  obtain ⟨r,hr,ok⟩:=toV
  let D:=action M e c k
  let A : DFA (Letter α k) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(i,j),Set.univ⟩
  have forms (w : List (Letter α k)) : A.evalFrom (i,j) w=(D.evalFrom i w,D.evalFrom j w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih];rfl
  obtain ⟨v,_,vi,vj⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 i hi j hj i hi r hr
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit A (i,j) K
    ⟨v,by rw [forms,vi,vj];exact fun bad => (mem_filter.mp bad).2 ok⟩
  rw [forms] at out
  exact out (mem_filter.mpr ⟨mem_product.mpr ⟨cellWord cu i hi w,cellWord cv j hj w⟩,
    pushHard entry cost (wl.trans kc) ed⟩)

#print axioms tenAcross
end LongReturns.Window57
