import LongEighteen
import FiveCheapBridge
import ProperEighteen

/-! Eighteen-state original-table and short-word conclusions,
with the discounted five-point expansion theorem as a reusable input. -/
namespace SixEighteenBridge
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem shortWord {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (rule : FiveCheapBridge.Rule M) (hs : M.IsSynchronizing) (n : Fintype.card Q=18)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (v : List α) (vl : v.length≤9)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤289 := by
  rcases FiveCheapBridge.split M rule hs reach v rank 7 (by omega) 3 (by decide) (by omega) with ⟨u,hu,ul⟩|⟨w,hw,b⟩
  · let K : DFA Unit Q := {start:=M.start,accept:=Set.univ,step:=fun q _ => M.evalFrom q v}
    obtain ⟨P,sub,size,quick⟩ := RankSixBalance.kernel_pool K ()
    change 4*Fintype.card Q≤P.card+10*(univ.image (fun q => M.evalFrom q v)).card at size
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) u hu P v.length sub
      (fun S h => ⟨v,le_rfl,quick S h⟩)
    norm_num [n,Nat.choose] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,by omega⟩

theorem at18 {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (rule : FiveCheapBridge.Rule M) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤6) (n : Fintype.card Q=18) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤289 := by
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  swap
  · obtain ⟨w,hw,b⟩ := ProperEighteen.reset M hs a rank n connected
    exact ⟨w,hw,by omega⟩
  by_cases six : (univ.image (fun q => M.step q a)).card=6
  · rcases LongEighteen.strong_exact M hs a six n connected with ⟨w,hw,b⟩|⟨v,vl,vr⟩
    · exact ⟨w,hw,by omega⟩
    · exact shortWord M rule hs n connected v vl vr
  · exact shortWord M rule hs n connected [a] (by simp) (by change (univ.image (fun q => M.step q a)).card≤5;omega)

end SixEighteenBridge

#print axioms SixEighteenBridge.shortWord
#print axioms SixEighteenBridge.at18
