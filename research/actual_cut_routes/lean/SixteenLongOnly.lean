import SixGateEnd
import TwoPoolInheritance
import TwentyTwoStrong

/-! The original six-point route either resets the table or yields a short rank-five prefix. -/
namespace SixteenLongOnly
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem ofPerm {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=16) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (einj : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (perm : ∀ v : List α,v.length≤6 → Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  classical
  have rad : Fintype.card Q<6+2*6 := by omega
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full 6 := full_orbit M reach a e c einj entry 6 rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤11 := by simp [n] at len;omega
  let ss := row M e c v
  have sz : (univ.image ss).card≤5 := by
    have up := (univ.image ss).card_le_univ
    by_contra! high
    have eq : (univ.image ss).card=(univ : Finset I).card := by simp at up ⊢;omega
    apply bad
    change Function.Injective ss
    exact (by simpa [Set.injOn_univ] using card_image_iff.mp eq : Function.Injective ss)
  by_cases few : (univ.image ss).card≤4
  · let t := a::(v++[a])
    have tr : (univ.image (fun q => M.evalFrom q t)).card≤4 := by
      have sub : univ.image (fun q => M.evalFrom q t) ⊆ (univ.image ss).image e := by
        intro q hq;obtain ⟨r,_,rfl⟩ := mem_image.mp hq
        exact mem_image.mpr ⟨ss (c r),mem_image_of_mem _ (mem_univ _),by simp [t,ss,row,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry]⟩
      exact (card_le_card sub).trans (card_image_le.trans few)
    obtain ⟨P,ps,pc,fast⟩ := RankSixBalance.kernel_pool M a
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) t tr P 1 ps (fun U hu => ⟨[a],by simp,fast U hu⟩)
    simp [t,n,rank,Nat.choose] at pc b
    exact ⟨w,hw,by omega⟩
  have rk : (univ.image (row M e c v)).card=5 := by change (univ.image ss).card=5;omega
  have allAt (k : ℕ) (hk : k≤6) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤6) (room : 16<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤6)
      (cap : 16<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have route (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k) (full : Full k) (lh : l+1≤12)
      (c1 : 3*11+4+3*(k+1)+4*(l+1)+15+2*(k+1)+3*(l+1)+12+1+12*(l+1)+7*(k-l)+36≤225)
      (c2 : 3*11+4+3*(k+1)+4*(l+1)+max (15+2*(l+1)+(k-l)) (5*(l+1)+3*(k-l))+12+109≤225) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 :=
    SixGateEnd.bound M hs a e c onto entry 16 n (by decide) l k lk chain full v bad rk 12 225 (by omega) lh
      (by omega) (by norm_num [Nat.choose];omega)
  by_cases f4 : Full 4
  · exact route 4 4 (by decide) (physical _ _ (by decide) (by decide) (by decide)) f4 (by decide) (by decide) (by decide)
  by_cases f5 : Full 5
  · exact route 3 5 (by decide) (inherited _ 4 _ (by decide) (by decide) (by decide) (by decide) f4) f5 (by decide) (by decide) (by decide)
  · exact route 1 6 (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) f5) fullmax (by decide) (by decide) (by decide)

#print axioms ofPerm
end SixteenLongOnly
