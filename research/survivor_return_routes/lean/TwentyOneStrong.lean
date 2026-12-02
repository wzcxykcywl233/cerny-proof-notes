import TripleEdgeCompression
import TripleCutTwentyOne
import LabeledSixRoute
import TailTwentyOne
import TwentyTwoStrong

/-! The six-state edge routing together with the three physical pool branches
gives a 400-letter reset word on a strongly connected 21-state table. -/
namespace RankSixTwentyOne
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls RankSixTwentyTwo
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=21) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤400 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,einj ((entry q).symm.trans eq)⟩

  by_cases perm : ∀ v : List α,v.length≤8 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    simp [n,Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have full := full_orbit M reach a e c einj entry 8 (by omega) perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  let ss (i : I) := c (M.evalFrom (e i) v)
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (ss i) := by simpa [h,ss,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have small : (univ.image ss).card≤5 := by
    have up := (univ.image ss).card_le_univ
    by_contra! high
    have eq : (univ.image ss).card=(univ : Finset I).card := by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  by_cases fewer : (univ.image ss).card≤4
  · have rank4 : (univ.image (fun q => M.evalFrom q (a::h))).card≤4 := by
      have sub : univ.image (fun q => M.evalFrom q (a::h)) ⊆ (univ.image ss).image e := by
        intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
        exact mem_image.mpr ⟨ss (c r),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_cons,entry,gate]⟩
      exact (card_le_card sub).trans (card_image_le.trans fewer)
    obtain ⟨P,ps,pc,fast⟩ := RankSixBalance.kernel_pool M a
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) (a::h) rank4 P 1 ps
      (fun U hu => ⟨[a],by simp,fast U hu⟩)
    simp [n,h,Nat.choose] at len b pc
    exact ⟨w,hw,by omega⟩
  have rk : (univ.image ss).card=5 := by omega
  have coll : ∃ x y : I,x≠y ∧ ss x=ss y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  let A := generator M e c 8
  let cheap (b : A) := b.val∈generator M e c 6
  let price (b : A) := if cheap b then 7 else 9
  have cp (b : A) (bc : cheap b) : price b≤7 := by simp [price,bc]
  have fp (b : A) : price b≤9 := by by_cases hb : cheap b <;> simp [price,hb]
  have reachA (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨t,act⟩ := positive A g
    exact ⟨t,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤WeightedBallGrowth.cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one
      obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  have chain6 : NoChain M e c 6 8 := ThreePoolGrowth.no_chain M reach a e c einj entry 6 8 (by decide) (by omega) perm
  have shorten := TripleEdgeCompression.shorten M hs n.le a e c onto entry A price cheap cp fp chain6 reachA raw h
    (by simp [h];simp [n] at len;omega) ss gate rk x y ne hit
  obtain ⟨P,psub,pcard,fsum,fast⟩ := ExactSixTail.exact_kernel M a e c entry
  have base := TailTwentyOne.thirty (fun i => (pool c {i}).card) (fsum.trans n)
  have route := fun (l : ℕ) (small : 2≤l) (le : l≤8) (chain : NoChain M e c l 8)
      (t : Bool) (unique : t=true → ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j) =>
    LabeledSixRoute.to_three M a e c entry l 8 small le reach einj chain t unique perm full v bad
  have finish (L K : ℕ) (hk : K≤P.card) (cap : L+113+(210-K)+1≤400)
      (entrance : ∃ (u : List α) (T : Finset I),T.card≤3 ∧ (∀ q,∃i∈T,M.evalFrom q u=e i) ∧ u.length≤L) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤400 := by
    obtain ⟨u,T,tc,lands,ul⟩ := entrance
    obtain ⟨z,zl,zt⟩ := shorten T tc
    have pair : (univ.image (fun q => M.evalFrom q (u++z))).card≤2 := by
      apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans zt
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands r
      exact mem_image.mpr ⟨i,hi,by rw [DFA.evalFrom_of_append,eq]⟩
    obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P psub fast (u++z) pair
    simp [n,Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have baseline : 27≤P.card := pcard ▸ base
  simp [n] at len
  by_cases chain : NoChain M e c 5 8
  · apply finish 103 27 baseline (by decide)
    obtain ⟨u,T,hr,act,hl⟩ := route 5 (by decide) (by decide) chain false (by simp)
    exact ⟨u,T,hr,act,by simp at hl;omega⟩
  by_cases single : ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j
  · apply finish 103 27 baseline (by decide)
    obtain ⟨u,T,hr,act,hl⟩ := route 6 (by decide) (by decide) chain6 true (fun _ => single)
    exact ⟨u,T,hr,act,by simp at hl;omega⟩
  unfold NoChain at chain
  push Not at chain single
  obtain ⟨X,Y,xn,xy,yp,sx,sy⟩ := chain
  obtain ⟨i,j,fi,fj,ij⟩ := single
  have ix := reflected M e c 5 8 (by decide) perm X sx
  have iy := reflected M e c 5 8 (by decide) perm Y sy.1
  have big := TripleCutTwentyOne.fixed_large M n reach e c einj perm X Y xn xy yp ix iy
  have far := TailTwentyOne.thirty_eight (fun t => (pool c {t}).card) (fsum.trans n) i j ij (big i fi) (big j fj)
  apply finish 107 36 (pcard ▸ far) (by decide)
  obtain ⟨u,T,hr,act,hl⟩ := route 6 (by decide) (by decide) chain6 false (by simp)
  exact ⟨u,T,hr,act,by simp at hl;omega⟩

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=21) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤400 := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong_exact M hs a six n reach
  have five : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
    change (univ.image (fun q => M.step q a)).card≤5;omega
  obtain ⟨w,hw,len⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] five
  simp [n,Nat.choose] at len
  exact ⟨w,hw,by omega⟩

#print axioms strong
end RankSixTwentyOne
