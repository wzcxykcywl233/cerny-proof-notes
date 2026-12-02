import ParamTripleEdge
import LabeledSixRoute
import TailTwentyOne

/-! With a transitive return menu and a two-orbit cheaper menu, concatenate
the labelled three-point prefix, the orbit-dependent edge route, and the
physical pair tail. -/
namespace GeneralSixPhysical
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (a : α) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (tiny : 2≤l) (lk : l≤k) (chain : NoChain M e c l k)
    (all : ∀ v : List α,v.length≤k → Function.Injective (row M e c v))
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) (rk : (univ.image (row M e c v)).card=5)
    (H B : ℕ) (len : v.length+1≤H)
    (c1 : 11*(l+1)+6*(k-l)+H≤B) (c2 : (k+1)+2*H+7*(l+1)+4*(k-l)≤B)
    (c3 : N-1+8*(l+1)+4*(k-l)+H≤B) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤3*v.length+4+3*(k+1)+4*(l+1)+B+(N.choose 2-(3*N-36))+1 := by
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
  obtain ⟨u,T,tc,lands,ul⟩ := LabeledSixRoute.to_three M a e c entry l k tiny lk reach ei chain false (by simp) all full v bad
  obtain ⟨z,zl,zt⟩ := ParamTripleEdge.shorten M hs N (l+1) (k-l) H B (by omega) n.le a e c onto entry A price cheap
    cp fp chain move raw h (by simpa [h] using len) s gate rk x y ne hit T tc c1 (by omega) c3
  have pair : (univ.image (fun q => M.evalFrom q (u++z))).card≤2 := by
    apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans zt
    intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,eq⟩ := lands r
    exact mem_image.mpr ⟨i,hi,by rw [DFA.evalFrom_of_append,eq]⟩
  obtain ⟨P,ps,pr,ts,fast⟩ := ExactSixTail.exact_kernel M a e c entry
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.three_affine (pool c {i}).card)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,ts,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at sum
  obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P ps fast (u++z) pair
  simp [n] at ul b
  exact ⟨w,hw,by omega⟩

#print axioms bound
end GeneralSixPhysical
