import AdaptiveSixPrefix
import SingleHoleExit

/-! Three-level prices for positive return words. A unique fixed point at
radius two saves one expensive move when the first hole avoids a pair. -/
namespace AdaptiveSixRoute
open Finset MulAction SixReturnMotion WeightedBallGrowth

def NoChain {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (l k : ℕ) :=
  ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
    Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X →
    Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Y → False

theorem to_three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q, M.step q a=e (c q))
    (l k : ℕ) (tiny : 2≤l) (lk : l≤k) (physical : ∀ x y, ∃ w : List α,M.evalFrom x w=y) (inj : Function.Injective e)
    (chain : NoChain M e c l k)
    (tight : Bool) (unique : tight=true → ∀ i j,TripleCutBalance.Fixed M e c i → TripleCutBalance.Fixed M e c j → i=j)
    (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
    (full : ∀ x : I, orbit (Subgroup.closure (generator M e c k)) x=Set.univ)
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤3 ∧ w.length≤(if tight then k+4 else k+1+(l+1)) + 2*(k+1)+3*(l+1)+3*v.length+4 := by
  classical
  let A := generator M e c k
  let s (i : I) := c (M.evalFrom (e i) v)
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by
    simpa [h,s,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have reach (i j : I) : ∃ w : List A, (action A).evalFrom i w=j := by
    obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨w,hw⟩ := positive A g
    exact ⟨w,(hw i).trans hg⟩
  let R := univ.image s
  have small : R.card≤5 := by
    have bound := R.card_le_univ
    by_contra! big
    have eq : R.card=(univ : Finset I).card := by simp at bound ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hit,ne⟩ := bad
  let cheap (b : A) := b.val∈generator M e c l
  let tinyMenu (b : A) := b.val∈generator M e c 2
  let price (b : A) := if tinyMenu b then 3 else if cheap b then l+1 else k+1
  have tp (b : A) (hb : tinyMenu b) : price b≤3 := by simp [price,hb]
  have cp (b : A) (hb : cheap b) : price b≤l+1 := by
    dsimp only [price];split <;> simp_all <;> omega
  have fp (b : A) : price b≤k+1 := by
    by_cases h : tinyMenu b
    · simp [price,h];omega
    by_cases h' : cheap b <;> simp [price,h,h'] <;> omega
  have growth := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega)
    cp fp reach chain
  have single : SingleHoleExit.Escapes price (if tight then k+4 else (k+1)+(l+1)) := by
    cases tight with
    | false => simpa using SingleHoleExit.of_growth price _ (growth 1)
    | true =>
      apply SingleHoleExit.of_fixed price tinyMenu 3 (k+1) tp fp reach
      have bridge (i : I) (fixed : SingleHoleExit.Fixed tinyMenu i) : TripleCutBalance.Fixed M e c i := by
        intro w wl
        let r := PoolBalls.row M e c w
        let b := Equiv.ofBijective r (Finite.injective_iff_bijective.mp (bij w (by omega)))
        have bk : b∈generator M e c k := ⟨w,by omega,fun _ => rfl⟩
        have bt : b∈generator M e c 2 := ⟨w,wl,fun _ => rfl⟩
        exact fixed ⟨b,bk⟩ bt
      exact fun i j fi fj => unique rfl i j (bridge i fi) (bridge j fj)
  have raw (u : List A) : ∃ t : List α,t.length≤cost price u ∧
      ∀ i,M.evalFrom (e i) t=e ((action A).evalFrom i u) := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b u ih =>
      have one : ∃ s : List α, s.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) s)=b.val i := by
        by_cases little : tinyMenu b
        · obtain ⟨s,sl,act⟩ := little
          have eq : price b=3 := by simp [price,show tinyMenu b from ⟨s,sl,act⟩]
          exact ⟨s,by omega,act⟩
        by_cases available : cheap b
        · have eq : price b=l+1 := by simp [price,little,available]
          obtain ⟨s,sl,act⟩ := available
          exact ⟨s,by omega,act⟩
        · obtain ⟨s,sl,act⟩ := b.property
          exact ⟨s,by simp [price,little,available];omega,act⟩
      obtain ⟨s,sl,act⟩ := one
      obtain ⟨t,tl,act'⟩ := ih
      refine ⟨(s++[a])++t,by simp only [cost_cons,List.length_append,List.length_singleton];omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) s) a) t=_
      rw [entry,act,act'];rfl
  obtain ⟨t,T,len,sz,act⟩ := AdaptiveSixPrefix.compress M e A price _ _ _ (growth 1) (growth 2) single raw h s gate x y ne hit R small
  let w := a::(h++t)
  have sub : univ.image (fun q => M.evalFrom q w) ⊆ T.image e := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,eq⟩ := act (s (c p)) (mem_image_of_mem _ (mem_univ _))
    exact mem_image.mpr ⟨j,hj,by simpa [w,DFA.evalFrom_cons,DFA.evalFrom_of_append,entry,gate] using eq.symm⟩
  refine ⟨w,(card_le_card sub).trans (card_image_le.trans sz),?_⟩
  simp only [w,h,List.length_append,List.length_cons,List.length_nil] at len ⊢
  omega

#print axioms to_three
end AdaptiveSixRoute
