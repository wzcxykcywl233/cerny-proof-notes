import BoundaryOutput
import RankSixFromSeventeen
import TailTwentyOne

/-! Numeric consequences of the generic two-orbit exit theorem at sixteen
states. All arithmetic, including skipped rank layers, is kernel checked. -/
namespace SixteenFinish
open Finset PoolBalls SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem four {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (t : List α) (len : t.length≤19) (r4 : (univ.image (fun q => M.evalFrom q t)).card≤4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  obtain ⟨w,hw,b⟩ := RankSixFromSeventeen.finish_four M hs a rank t r4
  norm_num [n,Nat.choose] at b
  exact ⟨w,hw,by omega⟩

theorem three {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (t : List α) (len : t.length≤52) (r3 : (univ.image (fun q => M.evalFrom q t)).card≤3) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  obtain ⟨P,ps,pr,tot,quick⟩ := ExactSixTail.exact_kernel M a e c entry
  have pop := sum_le_sum (s:=(univ : Finset I)) (fun i _ => ExactSixTail.two_affine (pool c {i}).card)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,tot,←pr,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n] at pop
  have two : ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card≤2 ∧ u.length≤118 := by
    by_cases sm : (univ.image (fun q => M.evalFrom q t)).card≤2
    · exact ⟨t,sm,by omega⟩
    obtain ⟨u,hr,hl⟩ := pin_image_compression M hs t (by omega)
    exact ⟨u,by omega,by omega⟩
  obtain ⟨u,hu,ul⟩ := two
  obtain ⟨w,hw,b⟩ := TailTwentyOne.from_two M hs (by omega) a P ps quick u hu
  norm_num [n,Nat.choose] at b
  exact ⟨w,hw,by omega⟩

theorem fiveCut {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (L : ℕ) (ll : L≤7) (cut : BoundaryOutput.Result M L 5 (2+L) (6+L) (12+L)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  rcases cut with ⟨v,vr,vl⟩|⟨w,hw,one|two⟩
  · exact three M hs a rank n v (by omega) (by omega)
  · norm_num [RouteIteration.bank,Finset.sum_range_succ,SinglePointPool.price] at one
    exact ⟨w,hw,by omega⟩
  · norm_num [RouteIteration.bank,Finset.sum_range_succ,DoublePointPool.price] at two
    exact ⟨w,hw,by omega⟩

theorem sixCut {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (cut : BoundaryOutput.Result M 1 6 2 7 12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  rcases cut with ⟨v,vr,vl⟩|⟨w,hw,one|two⟩
  · exact four M hs a rank n v (by omega) (by omega)
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

#print axioms fiveCut
#print axioms sixCut
end SixteenFinish
