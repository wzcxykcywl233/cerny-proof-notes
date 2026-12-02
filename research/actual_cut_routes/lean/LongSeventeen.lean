import ColorRoute
import TwoPoolInheritance
import TwentyTwoStrong

/-! The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace LongSeventeen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=17) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤256) ∨
    (∃ t : List α,t.length≤8 ∧ (univ.image (fun q => M.evalFrom q t)).card≤5) := by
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


  have rad : Fintype.card Q<6+2*6 := by omega
  by_cases perm : ∀ v : List α,v.length≤6 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    exact Or.inr ⟨a::(v++[a]),by simp;omega,five_image M a e c entry v bad⟩
  apply Or.inl
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 6 := full_orbit M reach a e c einj entry 6 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤12 := by simp [n] at len;omega
  have allAt (k : ℕ) (hk : k≤6) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤6) (room : 17<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤6)
      (cap : 17<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k)
      (budget : 4*12+5+5*(k+1)+7*(l+1)+16+122≤256) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤256 := by
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 17 n (by decide) l k lk chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  by_cases f4 : Full 4
  · exact route 4 4 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f4 (by decide)
  by_cases f5 : Full 5
  · exact route 4 5 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f5 (by decide)
  · exact route 2 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) fullmax (by decide)

#print axioms strong_exact
end LongSeventeen
