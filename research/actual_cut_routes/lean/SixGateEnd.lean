import ColorPhysical
import ThreeOrbitTail
import DisconnectedOrbit
import TwoPriceSixPrefix
import TailTwentyOne

/-! With a transitive return menu and a two-orbit cheaper menu, concatenate
the labelled three-point prefix, the orbit-dependent edge route, and the
physical pair tail. -/
namespace SixGateEnd
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) (r5 : (univ.image (row M e c v)).card=5)
    (H B : ℕ) (hl : v.length+1≤H) (minH : l+1≤H)
    (connPrice : 3*v.length+4+3*(k+1)+4*(l+1) + (N-1)+2*(k+1)+3*(l+1)+H
                 +1+12*(l+1)+7*(k-l)+3*H≤B)
    (discPrice : 3*v.length+4+3*(k+1)+4*(l+1) + max (N-1+2*(l+1)+(k-l)) (5*(l+1)+3*(k-l))+H
                 +(N.choose 2-(3*N-36))+1≤B) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc] <;> omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  obtain ⟨u,T,tc,lands,ul⟩ := TwoPriceSixPrefix.to_three M a e c entry l k lk chain full v bad
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  have getPair (z : List α) (zt : (T.image (fun i => M.evalFrom (e i) z)).card≤2) :
      (univ.image (fun q => M.evalFrom q (u++z))).card≤2 := by
    apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans zt
    intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,eq⟩ := lands r
    exact mem_image.mpr ⟨i,hi,by rw [DFA.evalFrom_of_append,eq]⟩
  let K : EdgeOrbitSix.Edge := {x,y}
  by_cases conn : ConnectedClassCount.Connected (EdgeOrbitSix.orbitEdges A K)
  · have num := ConnectedClassCount.count A move (EdgeOrbitSix.orbitEdges A K) (OrbitPairClasses.of_pair A K (card_pair ne)) conn
    have merge := ConnectedClassCount.synchronize A move s r5 x y ne hit conn
    have pair := OrbitGateSweep.sweep M e A price cheap (l+1) (k-l) cp fp chain raw h s gate merge
    have hd : h.length≤H := by simpa [h] using hl
    have last := ThreeOrbitTail.price A (l+1) (k-l) h.length H num minH hd
    obtain ⟨color,ontoColor,tight⟩ := ColorBall.kernel A price ((k+1)+1*(l+1)) ((k+1)+2*(l+1)) ((k+1)+3*(l+1))
      (grow 1) (grow 2) (grow 3) (by omega) K (card_pair ne)
    obtain ⟨z,zl,zt⟩ := ColorPhysical.shorten M hs a e c onto entry A price _ raw h s gate x y ne hit color ontoColor tight T tc
    obtain ⟨w,hw,b⟩ := ThreeOrbitTail.after_pair M a e c entry (u++z) (getPair z zt) _ pair
    simp [n,h] at zl b last
    exact ⟨w,hw,by omega⟩
  · obtain ⟨z,zl,zt⟩ := DisconnectedOrbit.compress M hs a e c onto entry A price cheap (l+1) (k-l) cp fp chain move raw h s gate x y ne hit conn T tc
    obtain ⟨P,ps,pr,ts,fast⟩ := ExactSixTail.exact_kernel M a e c entry
    have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.three_affine (pool c {i}).card)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,ts,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at sum
    obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P ps fast (u++z) (getPair z zt)
    simp [n,h] at zl b
    exact ⟨w,hw,by omega⟩

#print axioms bound
end SixGateEnd
