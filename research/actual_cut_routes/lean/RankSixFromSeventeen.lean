import FiveScaled
import ProperSeventeen
import LongSeventeen
import RankSixFromEighteen

/-! At seventeen states the short second singularity leaves at most four
points within 23 steps. The original six fibers contain at least sixteen
one-step kernel pairs. -/
namespace RankSixFromSeventeen
open Finset PoolBalls SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem finish_four {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6) (v : List α)
    (r4 : (univ.image (fun q => M.evalFrom q v)).card≤4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4*v.length+3*Fintype.card Q-8+
        ((Fintype.card Q).choose 2-(2*Fintype.card Q-18))+1 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  obtain ⟨P,ps,pr,t,quick⟩ := ExactSixTail.exact_kernel M a e c entry
  have count := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.two_affine (pool c {i}).card)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,t,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at count
  have hn : 6≤Fintype.card Q := by have cap := S.card_le_univ;change S.card=6 at rank;omega
  obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) v r4 P 1 ps (fun T hp => ⟨[a],by simp,quick T hp⟩)
  exact ⟨w,hw,by omega⟩

theorem at17 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : Fintype.card Q=17) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤256 := by
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  swap
  · obtain ⟨w,hw,b⟩ := ProperSeventeen.reset M hs a rank n connected
    exact ⟨w,hw,by omega⟩
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  swap
  · obtain ⟨w,hw,b⟩ := RankFiveFromTen.reset M hs a (show (univ.image (fun q => M.step q a)).card≤5 by omega) (by omega)
    exact ⟨w,hw,by simpa [n] using b⟩
  rcases LongSeventeen.strong_exact M hs a six n connected with solved|⟨v,vl,vr⟩
  · exact solved
  rcases FiveScaled.splitPrefix M hs connected v vr 7 (by omega) 3 (by decide) (by omega) 14 15
    (by omega) (by omega) (by omega) with ⟨u,ru,ul⟩|⟨w,hw,b⟩
  · obtain ⟨w,hw,b⟩ := finish_four M hs a six (v++u) ru
    norm_num [n,Nat.choose] at b
    simp only [List.length_append] at ul
    exact ⟨w,hw,by omega⟩
  · exact ⟨v++w,hw,by simp;omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6)
    (n : 17≤Fintype.card Q) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases later : 18≤Fintype.card Q
  · exact RankSixFromEighteen.square M hs a rank later
  have eq : Fintype.card Q=17 := by omega
  obtain ⟨w,hw,b⟩ := at17 M hs a rank eq
  exact ⟨w,hw,by simpa [eq] using b⟩

#print axioms at17
#print axioms square
end RankSixFromSeventeen
