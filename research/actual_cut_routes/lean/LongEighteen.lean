import ColorRoute
import TwoPoolInheritance
import TwentyTwoStrong

/-! The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace LongEighteen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=18) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤282) ∨
    (∃ t : List α,t.length≤9 ∧ (univ.image (fun q => M.evalFrom q t)).card≤5) := by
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


  have rad : Fintype.card Q<6+2*7 := by omega
  by_cases perm : ∀ v : List α,v.length≤7 → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    exact Or.inr ⟨a::(v++[a]),by simp;omega,five_image M a e c entry v bad⟩
  apply Or.inl
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 7 := full_orbit M reach a e c einj entry 7 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤13 := by simp [n] at len;omega
  have allAt (k : ℕ) (hk : k≤7) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤7) (room : 18<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤7)
      (cap : 18<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k)
      (budget : 4*13+5+5*(k+1)+7*(l+1)+17+136≤282) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤282 := by
    obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry 18 n (by decide) l k lk chain full v bad
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  by_cases f5 : Full 5
  · exact route 5 5 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f5 (by decide)
  by_cases f6 : Full 6
  · exact route 3 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) f6 (by decide)
  · exact route 1 7 (by decide) (inherited _ 6 _ (by decide) (by decide) (by decide) (by decide) f6) fullmax (by decide)

#print axioms strong_exact
end LongEighteen
