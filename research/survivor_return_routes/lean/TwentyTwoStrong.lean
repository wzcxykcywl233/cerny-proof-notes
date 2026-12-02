import AdaptiveSixRoute
import ExactSixTail
import WeightSixSmall

/-! The three-cell branch on 22 physical states. All word lengths are on
the original alphabet, with the true one-letter kernel reused for the tail. -/
namespace RankSixTwentyTwo
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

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

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=22) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤440 := by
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

  by_cases perm : ∀ v : List α,v.length≤9 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    simp [n,Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have full := full_orbit M reach a e c einj entry 9 (by omega) perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  obtain ⟨P,psub,pcard,fsum,fast⟩ := ExactSixTail.exact_kernel M a e c entry
  have base := ExactSixTail.thirty (fun i => (pool c {i}).card) (fsum.trans n)
  have route := fun (l : ℕ) (small : 2≤l) (le : l≤9) (chain : NoChain M e c l 9)
      (t : Bool) (unique : t=true → ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j) =>
    AdaptiveSixRoute.to_three M a e c entry l 9 small le reach einj chain t unique perm full v bad
  have finish (L K : ℕ) (hk : K≤P.card) (cap : 2*L+20+(231-K)+1≤440)
      (entrance : ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card≤3 ∧ u.length≤L) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤440 := by
    obtain ⟨u,hr,hl⟩ := entrance
    obtain ⟨w,hw,b⟩ := ExactSixTail.finish M hs (by omega) a P psub fast u hr
    simp [n,Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  have baseline : 30≤P.card := pcard ▸ base
  simp [n] at len
  by_cases chain : NoChain M e c 5 9
  · apply finish 109 30 baseline (by decide)
    obtain ⟨u,hr,hl⟩ := route 5 (by decide) (by decide) chain false (by simp)
    exact ⟨u,hr,by simp at hl;omega⟩
  have chain6 : NoChain M e c 6 9 := ThreePoolGrowth.no_chain M reach a e c einj entry 6 9 (by decide) (by omega) perm
  by_cases single : ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j
  · apply finish 109 30 baseline (by decide)
    obtain ⟨u,hr,hl⟩ := route 6 (by decide) (by decide) chain6 true (fun _ => single)
    exact ⟨u,hr,by simp at hl;omega⟩
  unfold NoChain at chain
  push Not at chain single
  obtain ⟨X,Y,xn,xy,yp,sx,sy⟩ := chain
  obtain ⟨i,j,fi,fj,ij⟩ := single
  have ix := reflected M e c 5 9 (by decide) perm X sx
  have iy := reflected M e c 5 9 (by decide) perm Y sy.1
  have big := TripleCutBalance.fixed_large M n reach e c einj perm X Y xn xy yp ix iy
  have far := ExactSixTail.thirty_eight (fun t => (pool c {t}).card) (fsum.trans n) i j ij (big i fi) (big j fj)
  apply finish 113 38 (pcard ▸ far) (by decide)
  obtain ⟨u,hr,hl⟩ := route 6 (by decide) (by decide) chain6 false (by simp)
  exact ⟨u,hr,by simp at hl;omega⟩

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=22) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤440 := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong_exact M hs a six n reach
  have five : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
    change (univ.image (fun q => M.step q a)).card≤5;omega
  obtain ⟨w,hw,len⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] five
  simp [n,Nat.choose] at len
  exact ⟨w,hw,by omega⟩

#print axioms strong
end RankSixTwentyTwo
