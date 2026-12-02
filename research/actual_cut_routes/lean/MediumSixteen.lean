import ColorRoute
import RankSixFromSeventeen
import TwoPoolInheritance
import TwentyTwoStrong

/-! The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace MediumSixteen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (N : ℕ) (n : Fintype.card Q=N) (dims : N=14 ∨ N=15) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤224 := by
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


  let k := 5
  let l := if N=14 then 3 else 4
  have rad : Fintype.card Q<6+2*k := by rcases dims with n'|n' <;> simp [k,n'] <;> omega
  by_cases perm : ∀ v : List α,v.length≤k → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    let t := a::(v++[a])
    have len : t.length≤k+2 := by simp [t];omega
    have tr := five_image M a e c entry v bad
    have top : t.length≤7 := by simpa [k] using len
    rcases FiveScaled.splitPrefix M hs reach t tr 6 (by omega) 3 (by decide) (by omega) 14 13 (by omega) (by omega) (by omega) with ⟨u,hu,ul⟩|⟨u,hw,b⟩
    · obtain ⟨w,hw,b⟩ := RankSixFromSeventeen.finish_four M hs a rank (t++u) hu
      refine ⟨w,hw,?_⟩
      rcases dims with rfl|rfl <;> norm_num [n,Nat.choose] at b <;> simp only [List.length_append] at ul <;> omega
    · exact ⟨t++u,hw,by simp;omega⟩
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full k := full_orbit M reach a e c einj entry k rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have cap : Fintype.card Q<6+3*l := by rcases dims with rfl|rfl <;> simp [l,n]
  have kl : l≤k := by rcases dims with rfl|rfl <;> decide
  have chain := ThreePoolGrowth.no_chain M reach a e c einj entry l k kl cap perm
  obtain ⟨w,hw,b⟩ := ColorRoute.bound M hs a e c onto entry N n (by omega) l k kl chain fullmax v bad
  refine ⟨w,hw,?_⟩
  rcases dims with rfl|rfl <;> simp [n,l,k,Nat.choose] at len b ⊢ <;> omega

#print axioms strong_exact
end MediumSixteen
