import RankSixFromFourteen
import DistanceLayers

/-!
# A necessary configuration for an unresolved thirteen-state table

A minimal nonpermutation return and the simultaneous arrival of its
physical layers are derived here from the original table, including the
case where the rank-five entrance is not specified in advance.
-/
namespace LongReturns
/- Necessary windows for a thirteen-state counterexample. Here the depth
counts only the intermediate word, so the five-state prefix has length
d+2. The final inequality prices every possible four-state prefix. -/
namespace ThirteenOdd
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem five_image {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
  let s (i : I) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤5 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset I).card := by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (e : I→Q) (c : Q→I)

def Full (k : ℕ) : Prop :=
  ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ

omit [Fintype Q] [DecidableEq Q] in
theorem chainSelf (k : ℕ) (full : Full M e c k) : NoChain M e c k k := by
  intro X Y xn xy yp _ sy
  let A := generator M e c k
  have reach (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans eq⟩
  obtain ⟨x,hx,a,out⟩ := WeightedBallGrowth.full_can_leave (action A) reach Y (xn.mono xy.le) yp
  exact out (sy x hx a a.property)

def Window (d : ℕ) : Prop :=
  (d=3 ∧ ¬Full M e c 2) ∨
  (d=4 ∧ ¬Full M e c 3) ∨
  (d=6 ∧ ¬Full M e c 2 ∧
    ((Full M e c 3 ∧ ¬NoChain M e c 2 3) ∨ (¬Full M e c 3 ∧ ¬NoChain M e c 1 4))) ∨
  (d=7 ∧ ¬Full M e c 3 ∧ ¬NoChain M e c 1 4) ∨
  (d=8 ∧ ¬Full M e c 3 ∧ ¬NoChain M e c 0 4)

set_option maxHeartbeats 1800000 in
theorem frontier (hs : M.IsSynchronizing) (a : α) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (short : ∀ w : List α,w.length≤4 → 6≤(univ.image (fun q => M.evalFrom q w)).card)
    (slow : ∀ w : List α,M.IsSynchronizingWord w → 144<w.length) :
    ∃ v : List α, ¬Function.Injective (row M e c v) ∧
      (∀ u : List α,u.length<v.length → Function.Injective (row M e c u)) ∧
      Window M e c v.length ∧
      (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card=5 ∧
      (∀ z : List α,(univ.image (fun q => M.evalFrom q z)).card≤4 → 76<5*z.length+2*v.length) := by
  classical
  obtain ⟨p,len,notp⟩ := short_fiber_collision M hs c onto e (by decide)
  have small : p.length≤8 := by simp [n] at len;omega
  let loss (j : ℕ) := ∃ u : List α,u.length=j ∧ ¬Function.Injective (row M e c u)
  have found : ∃ j,loss j := ⟨p.length,p,rfl,notp⟩
  obtain ⟨v,vl,bad⟩ := Nat.find_spec found
  have vd : v.length≤8 := vl.le.trans ((Nat.find_min' found (show loss p.length from ⟨p,rfl,notp⟩)).trans small)
  have earlier (u : List α) (ul : u.length<v.length) : Function.Injective (row M e c u) := by
    by_contra ne
    exact Nat.find_min found (show u.length<Nat.find found by omega) ⟨u,rfl,ne⟩
  have rank := five_image M a e c entry v bad
  have three : 3≤v.length := by
    by_contra! le
    have low := short (a::(v++[a])) (by simp;omega)
    omega
  have price (z : List α) (hz : (univ.image (fun q => M.evalFrom q z)).card≤4) :
      76<5*z.length+2*v.length := by
    obtain ⟨w,hw,wl⟩ := MixedFiveFour.reset M hs (by omega) _ rank z hz
    have lower := slow w hw
    simp [n] at wl
    omega
  have exactRank : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card=5 := by
    by_contra ne
    have low := price (a::(v++[a])) (by omega)
    simp at low
    omega
  refine ⟨v,bad,earlier,?_,exactRank,price⟩
  have block (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full M e c k)
      (cost : 5*v.length+4+9*(k+1)+10*(l+1)+3*13≤144) : False := by
    obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) l k lk chain full v bad
    exact (not_lt_of_ge (wl.trans cost)) (slow w hw)
  have small2 (d : v.length≤6) : ¬Full M e c 2 :=
    fun f => block 2 2 le_rfl (chainSelf M e c 2 f) f (by omega)
  have small3 (d : v.length≤5) : ¬Full M e c 3 :=
    fun f => block 3 3 le_rfl (chainSelf M e c 3 f) f (by omega)
  unfold Window
  by_cases d3 : v.length=3
  · exact Or.inl ⟨d3,small2 (by omega)⟩
  by_cases d4 : v.length=4
  · exact Or.inr (Or.inl ⟨d4,small3 (by omega)⟩)
  have p4 (w : List α) (wl : w.length≤4) := earlier w (by omega)
  have f4 : Full M e c 4 := full_orbit M reach a e c ei entry 4 (by omega) p4
  by_cases d5 : v.length=5
  · have chain := TwoPoolInheritance.inherit M reach e c ei onto 2 3 4
      (by decide) (by decide) (by omega) p4 (small3 (by omega))
    exact (block 2 4 (by decide) chain f4 (by omega)).elim
  by_cases d6 : v.length=6
  · right;right;left
    refine ⟨d6,small2 (by omega),?_⟩
    by_cases f3 : Full M e c 3
    · exact Or.inl ⟨f3,fun chain => block 2 3 (by decide) chain f3 (by omega)⟩
    · exact Or.inr ⟨f3,fun chain => block 1 4 (by decide) chain f4 (by omega)⟩
  right;right;right
  by_cases d7 : v.length=7
  · have chain := LateSix.noChain M reach e c onto 2 3 6 (by decide) (by decide) (by omega)
      (fun w wl => earlier w (by omega)) ⟨v,bad⟩
    exact Or.inl ⟨d7,fun f => block 2 3 (by decide) chain f (by omega),
      fun c1 => block 1 4 (by decide) c1 f4 (by omega)⟩
  have d8 : v.length=8 := by omega
  have chain := LateSix.noChain M reach e c onto 1 3 7 (by decide) (by decide) (by omega)
    (fun w wl => earlier w (by omega)) ⟨v,bad⟩
  exact Or.inr ⟨d8,fun f => block 1 3 (by decide) chain f (by omega),
    fun c0 => block 0 4 (by decide) c0 f4 (by omega)⟩

end ThirteenOdd


namespace ThirteenOdd
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (e : I→Q) (c : Q→I)

theorem simultaneous (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (onto : Function.Surjective c) (l k D : ℕ) (lk : l≤k) (kd : k≤D)
    (sat : Fintype.card Q-6≤D+l)
    (perm : ∀ v : List α,v.length≤D → Function.Injective (row M e c v))
    (late : ∃ u : List α,¬ Function.Injective (row M e c u))
    (split : ¬NoChain M e c l k) :
    ∀ j,j<D-l → LateFrontier.Uniform M e j := by
  classical
  intro j jl
  by_contra miss
  apply split
  intro X Y xn xy yp sx sy
  have xu:=PoolBalls.reflected M e c l k lk (fun w wl => perm w (wl.trans kd)) X sx
  have yu:=PoolBalls.reflected M e c l k lk (fun w wl => perm w (wl.trans kd)) Y sy
  let g : I → Fin 3 := fun i => if i∈X then 0 else if i∈Y then 1 else 2
  have sur : Function.Surjective g:=by
    obtain ⟨x,hx⟩:=xn
    obtain ⟨y,hyY,hyX⟩:=not_subset.mp xy.2
    obtain ⟨z,hz⟩ : ∃ z,z∉Y:=by by_contra! nh; exact yp (eq_univ_of_forall nh)
    intro b
    fin_cases b
    · exact ⟨x,by simp [g,hx]⟩
    · exact ⟨y,by simp [g,hyX,hyY]⟩
    · have nz : z∉X:=fun h => hz (xy.1 h)
      exact ⟨z,by simp [g,nz,hz]⟩
  have st (w : List α) (wl : w.length≤l) (i : I) : g (row M e c w i)=g i:=by
    simp [g,xu w wl i,yu w wl i]
  exact miss (LateFrontier.rigid M e c g reach onto sur l D (lk.trans kd) perm late st
    (by simpa [I] using sat) j jl)

def Rigidity (d : ℕ) : Prop :=
  (d=6 → Full M e c 3 → ∀ j,j<3 → LateFrontier.Uniform M e j) ∧
  (d=7 → ∀ j,j<5 → LateFrontier.Uniform M e j) ∧
  (d=8 → ∀ j,j<7 → LateFrontier.Uniform M e j)

/-- A counterexample must pass every one of the following tests for
each rank-six letter, with a single choice of a shortest middle word. -/
theorem necessary (hs : M.IsSynchronizing) (a : α) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (slow : ¬∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144) :
    ∃ (f : I→Q) (g : Q→I),Function.Injective f ∧ Function.Surjective g ∧
      (∀ q,M.step q a=f (g q)) ∧
      (∀ w : List α,w.length≤4 → 6≤(univ.image (fun q => M.evalFrom q w)).card) ∧
      ∃ v : List α,¬Function.Injective (row M f g v) ∧
        (∀ u : List α,u.length<v.length → Function.Injective (row M f g u)) ∧
        Window M f g v.length ∧ Rigidity M f g v.length ∧
        (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card=5 ∧
        (∀ z : List α,(univ.image (fun q => M.evalFrom q z)).card≤4 → 76<5*z.length+2*v.length) := by
  classical
  have short (t : List α) (tl : t.length≤4) : 6≤(univ.image (fun q => M.evalFrom q t)).card := by
    by_contra! low
    exact slow (rankFiveShort M hs (by omega) [a] rank.le t (by omega) 144
      (Or.inr ⟨reach,3,by omega,by simp [n];omega,by simp [n];omega⟩))
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  obtain ⟨v,bad,earlier,win,exactRank,cost⟩ := frontier M e c hs a n reach ei onto entry short
    (fun w hw => by by_contra! le;exact slow ⟨w,hw,le⟩)
  refine ⟨e,c,ei,onto,entry,short,v,bad,earlier,win,?_,exactRank,cost⟩
  have allAt (D : ℕ) (lt : D<v.length) (u : List α) (ul : u.length≤D) := earlier u (by omega)
  unfold Window at win
  refine ⟨?_,?_,?_⟩
  · intro size full
    have no : ¬NoChain M e c 2 3 := by
      rcases win with a|a|⟨_,_,⟨_,h⟩|⟨neg,_⟩⟩|a|a
      · omega
      · omega
      · exact h
      · exact (neg full).elim
      · omega
      · omega
    exact simultaneous M e c reach onto 2 3 5 (by decide) (by decide) (by omega)
      (allAt 5 (by omega)) ⟨v,bad⟩ no
  · intro size
    have no : ¬NoChain M e c 1 4 := by
      rcases win with a|a|a|⟨_,_,h⟩|a <;> first | exact h | omega
    exact simultaneous M e c reach onto 1 4 6 (by decide) (by decide) (by omega)
      (allAt 6 (by omega)) ⟨v,bad⟩ no
  · intro size
    have no : ¬NoChain M e c 0 4 := by
      rcases win with a|a|a|a|⟨_,_,h⟩ <;> first | exact h | omega
    exact simultaneous M e c reach onto 0 4 7 (by decide) (by decide) (by omega)
      (allAt 7 (by omega)) ⟨v,bad⟩ no

#print axioms frontier
#print axioms necessary
end ThirteenOdd
end LongReturns
