import RankSixShortReturn
import SixThreePrefix
import SixPairTail
import SixTerminal25

/-! A 25-state synchronizing DFA with an original letter of rank at most six
resets within 566 original letters. Larger carriers use the coarse bound. -/
namespace RankSixTwentyFive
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

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=25) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤566 := by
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
  by_cases perm : ∀ v : List α, v.length≤10 → Function.Injective (fun i => c (M.evalFrom (e i) v))
  · have full := full_orbit M reach a e c einj entry 10 (by omega) perm
    obtain ⟨v,l,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    obtain ⟨u,h3,ul⟩ := SixThreePrefix.to_three M a e c entry 10 full v bad
    obtain ⟨w,hw,b⟩ := SixPairTail.finish M hs (by omega) a rank.le u h3
    rw [n] at l b
    norm_num [Nat.choose] at b
    simp at l
    exact ⟨w,hw,by omega⟩
  · push Not at perm
    obtain ⟨v,vl,bad⟩ := perm
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank.le (a::(v++[a])) (five_image M a e c entry v bad)
    rw [n] at b
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩

theorem at25 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=25) : ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤566 := by
  classical
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · obtain ⟨D,d,closed,hsD,reachD⟩ := CernyTerminalSplice.exists_terminal M hs
    by_cases all : D=univ
    · have reach (x y : Q) : ∃ w : List α, M.evalFrom x w=y := by
        have mem (q : Q) : q∈D := by simp [all]
        obtain ⟨w,h⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
        exact ⟨w,by simpa only [CernyTerminalSplice.restricted_eval] using congrArg Subtype.val h⟩
      exact strong M hs a six n reach
    · have proper : D.card<Fintype.card Q := by
        simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,all⟩)
      obtain ⟨w,hw,b⟩ := SixTerminal25.proper M hs a rank n D d closed proper hsD
      exact ⟨w,hw,by omega⟩
  · have small : (univ.image (fun q => M.evalFrom q [a])).card≤5 := by
      change (univ.image (fun q => M.step q a)).card≤5;omega
    obtain ⟨w,hw,b⟩ := RankSixBalance.finish_from_five M hs (by omega) a rank [a] small
    rw [n] at b
    norm_num [Nat.choose] at b
    exact ⟨w,hw,by omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 25≤Fintype.card Q) : ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases large : 26≤Fintype.card Q
  · exact RankSixBalance.square M hs a rank large
  have eq : Fintype.card Q=25 := by omega
  obtain ⟨w,hw,b⟩ := at25 M hs a rank eq
  exact ⟨w,hw,by rw [eq];norm_num;omega⟩

#print axioms at25
#print axioms square
end RankSixTwentyFive
