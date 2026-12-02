import ExactSixTail
import RankSixBalance

/-! The affine lower bound C(b,2) ≥ 2b-3 counts ten fast kernel pairs
for a fourteen-state table with a rank-six entry. -/
namespace FourteenBudget
open Finset PoolBalls SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=14) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤244 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  obtain ⟨P,ps,pr,t,quick⟩ := ExactSixTail.exact_kernel M a e c entry
  have count := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.two_affine (pool c {i}).card)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,t,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at count
  obtain ⟨v,vr,vl⟩ := RankSixBalance.five_of_six M hs (by omega) a rank.le
  obtain ⟨u,ur,ul⟩ := RankSixBalance.four_of_five M hs (by omega) v vr
  obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) u ur P 1 ps (fun T hp => ⟨[a],by simp,quick T hp⟩)
  norm_num [n,Nat.choose] at b
  exact ⟨w,hw,by omega⟩

#print axioms reset
end FourteenBudget
