import WeightedSixPrefix
import SixPairTail
import ProperTerminal
import RankSixTwentyFive

/-! Weighted three-pool compression for 22, 23, and 24 states. The resulting
23- and 24-state words meet the quadratic budget. -/
namespace RankSixFromTwentyThree
open Finset SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

private theorem five_image {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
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

def budget (n : ℕ) := if n=22 then 450 else if n=23 then 475 else 515

theorem strong_exact {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=22 ∨ Fintype.card Q=23 ∨ Fintype.card Q=24) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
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
  let k := if Fintype.card Q≤23 then 9 else 10
  let l := if Fintype.card Q≤23 then 6 else 7
  have sizes : l≤k ∧ Fintype.card Q<6+3*l ∧ Fintype.card Q<6+2*k := by
    rcases n with hn|hn|hn <;> simp [k,l,hn]
  by_cases perm : ∀ v : List α, v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v))
  · have full := full_orbit M reach a e c einj entry k sizes.2.2 perm
    obtain ⟨v,len,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    obtain ⟨u,h3,ul⟩ := WeightedSixPrefix.to_three M a e c entry l k sizes.1 reach einj sizes.2.1 perm full v bad
    obtain ⟨w,hw,b⟩ := SixPairTail.finish M hs (by omega) a rank.le u h3
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn|hn <;> simp [k,l,hn,budget,Nat.choose] at ul len b ⊢ <;> omega
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn|hn <;> simp [k,hn,budget,Nat.choose] at vl b ⊢ <;> omega

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=22 ∨ Fintype.card Q=23 ∨ Fintype.card Q=24)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · exact strong_exact M hs a six n reach
  · have sm : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
      change (univ.image (fun q => M.step q a)).card≤5;omega
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] sm
    refine ⟨w,hw,?_⟩
    rcases n with hn|hn|hn <;> norm_num [hn,budget,Nat.choose] at b ⊢ <;> omega

#print axioms strong
end RankSixFromTwentyThree
