import GeneralSixPhysical
import TwoPoolInheritance
import FiveWordSplit
import TwentyTwoStrong

/-! Explicit original-word bounds in the four small terminal dimensions.
The two larger ones meet their own quadratic budgets. -/
namespace RankSixNineteen
open Finset SixReturnMotion AdaptiveSixRoute PoolBalls
open RankSixTwentyTwo (five_image)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

def budget (n : ℕ) := if n=16 then 268 else if n=17 then 283 else if n=18 then 301 else if n=19 then 320 else 349
def radius (n : ℕ) := if n≤17 then 6 else if n=20 then 8 else 7

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (N : ℕ) (n : Fintype.card Q=N) (sizes : N=16 ∨ N=17 ∨ N=18 ∨ N=19 ∨ N=20)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤budget N := by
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


  have rad : Fintype.card Q<6+2*(radius N) := by
    rcases sizes with hn|hn|hn|hn|hn <;> simp [n,hn,radius]
  by_cases perm : ∀ v : List α,v.length≤radius N → Function.Injective (row M e c v)
  swap
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    let t := a::(v++[a])
    have tl : t.length≤radius N+2 := by simp [t];omega
    let j := if N≤18 then 7 else 8
    have room : Fintype.card Q<5+2*j := by rcases sizes with hn|hn|hn|hn|hn <;> simp [n,hn,j]
    rcases FiveWordSplit.split M hs reach t (five_image M a e c entry v bad) j room with ⟨u,hu,ul⟩|⟨w,hw,wl⟩
    · obtain ⟨P,ps,pc,fast⟩ := RankSixBalance.kernel_pool M a
      obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) u hu P 1 ps
        (fun U hu => ⟨[a],by simp,fast U hu⟩)
      refine ⟨w,hw,?_⟩
      rcases sizes with hn|hn|hn|hn|hn <;> simp [n,hn,rank,radius,j,budget,Nat.choose] at tl ul pc b ⊢ <;> omega
    · refine ⟨w,hw,?_⟩
      rcases sizes with hn|hn|hn|hn|hn <;> simp [n,hn,radius,j,budget] at tl wl ⊢ <;> omega
  let Full (k : ℕ) := ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ
  have fullmax : Full (radius N) := full_orbit M reach a e c einj entry (radius N) rad perm
  obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have vl : v.length≤N-5 := by simp [n] at len;omega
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
        exact mem_image.mpr ⟨ss (c r),mem_image_of_mem _ (mem_univ _),by
          simp [t,ss,row,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry]⟩
      exact (card_le_card sub).trans (card_image_le.trans few)
    obtain ⟨P,ps,pc,fast⟩ := RankSixBalance.kernel_pool M a
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) t tr P 1 ps
      (fun U hu => ⟨[a],by simp,fast U hu⟩)
    refine ⟨w,hw,?_⟩
    rcases sizes with hn|hn|hn|hn|hn <;> simp [t,n,hn,budget,rank,Nat.choose] at pc b vl ⊢ <;> omega
  have rk : (univ.image (row M e c v)).card=5 := by change (univ.image ss).card=5;omega
  have allAt (k : ℕ) (hk : k≤radius N) (v : List α) (vv : v.length≤k) := perm v (vv.trans hk)
  have physical (l k : ℕ) (lk : l≤k) (hk : k≤radius N) (room : N<6+3*l) : NoChain M e c l k :=
    ThreePoolGrowth.no_chain M reach a e c einj entry l k lk (by omega) (allAt k hk)
  have inherited (l m k : ℕ) (lm : l≤ m) (mk : m≤k) (hk : k≤radius N)
      (cap : N<6+2*m+l) (no : ¬Full m) : NoChain M e c l k :=
    TwoPoolInheritance.inherit M reach e c einj onto l m k lm mk (by omega) (allAt k hk) no
  have useRoute (l k B : ℕ) (tiny : 2≤l) (lk : l≤k) (hk : k≤radius N) (chain : NoChain M e c l k) (full : Full k)
      (c1 : 11*(l+1)+6*(k-l)+(N-4)≤B)
      (c2 : (k+1)+2*(N-4)+7*(l+1)+4*(k-l)≤B)
      (c3 : N-1+8*(l+1)+4*(k-l)+(N-4)≤B)
      (total : 3*(N-5)+4+3*(k+1)+4*(l+1)+B+(N.choose 2-(3*N-36))+1≤budget N) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤budget N := by
    obtain ⟨w,hw,b⟩ := GeneralSixPhysical.bound M hs reach a e c einj onto entry N n (by omega) l k tiny lk chain
      (allAt k hk) full v bad rk (N-4) B (by omega) c1 c2 c3
    exact ⟨w,hw,by omega⟩
  rcases sizes with rfl|rfl|rfl|rfl|rfl
  · exact useRoute 4 6 79 (by decide) (by decide) (by decide) (physical _ _ (by decide) (by decide) (by decide)) fullmax (by decide) (by decide) (by decide) (by decide)
  · exact useRoute 4 6 80 (by decide) (by decide) (by decide) (physical _ _ (by decide) (by decide) (by decide)) fullmax (by decide) (by decide) (by decide) (by decide)
  · by_cases no5 : Full 5
    · exact useRoute 5 5 80 (by decide) (by decide) (by decide) (physical _ _ (by decide) (by decide) (by decide)) no5 (by decide) (by decide) (by decide) (by decide)
    · exact useRoute 3 7 82 (by decide) (by decide) (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) no5) fullmax (by decide) (by decide) (by decide) (by decide)
  · by_cases no5 : Full 5
    · exact useRoute 5 5 81 (by decide) (by decide) (by decide) (physical _ _ (by decide) (by decide) (by decide)) no5 (by decide) (by decide) (by decide) (by decide)
    by_cases no6 : Full 6
    · exact useRoute 4 6 82 (by decide) (by decide) (by decide) (inherited _ 5 _ (by decide) (by decide) (by decide) (by decide) no5) no6 (by decide) (by decide) (by decide) (by decide)
    · exact useRoute 2 7 79 (by decide) (by decide) (by decide) (inherited _ 6 _ (by decide) (by decide) (by decide) (by decide) no6) fullmax (by decide) (by decide) (by decide) (by decide)
  · by_cases no6 : Full 6
    · exact useRoute 5 6 88 (by decide) (by decide) (by decide) (physical _ _ (by decide) (by decide) (by decide)) no6 (by decide) (by decide) (by decide) (by decide)
    · exact useRoute 3 8 90 (by decide) (by decide) (by decide) (inherited _ 6 _ (by decide) (by decide) (by decide) (by decide) no6) fullmax (by decide) (by decide) (by decide) (by decide)

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (N : ℕ) (n : Fintype.card Q=N) (sizes : N=16 ∨ N=17 ∨ N=18 ∨ N=19 ∨ N=20)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤budget N := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong_exact M hs a six N n sizes reach
  have five : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
    change (univ.image (fun q => M.step q a)).card≤5;omega
  obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] five
  refine ⟨w,hw,?_⟩
  rcases sizes with hn|hn|hn|hn|hn <;> simp [n,hn,budget,Nat.choose] at b ⊢ <;> omega

#print axioms strong
end RankSixNineteen
