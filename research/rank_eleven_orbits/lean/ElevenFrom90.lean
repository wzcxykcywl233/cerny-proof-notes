import ElevenFrom91
import AffinePrices
import OrbitMiddle
import CompactEleven
import FourCells
import FourSeven

/-! A uniform early estimate, then the terminal-component argument. -/
namespace LongReturns.Window55
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fourBudget (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 87≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/4+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+4*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+397≤36*v.length+84*Fintype.card Q+7*(l+1) := by
  let k:=v.length-1
  let E:=v.length+4*Fintype.card Q-22
  have bill : ∀ w : List α,w.length+375≤35*v.length+80*Fintype.card Q+(E+7*(l+1)) →
      w.length+397≤36*v.length+84*Fintype.card Q+7*(l+1) := by intro w h;omega
  have good : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u) :=
    fun u h => earlier u (by omega)
  suffices p : ¬Two M e c k k → ∀ P R : ℕ,PairIn M 3 P → PairIn M 5 R →
      PairIn M 7 E → PairIn M 2 (P+R+(E+7*(l+1))+Fintype.card Q) by
    obtain ⟨w,hw,wl⟩:=compactEleven M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      (E+7*(l+1)) (fun _ => p) (by omega)
    exact ⟨w,hw,bill w wl⟩
  intro multi P R p3 p5 p7
  rcases fourCellsAt M reach e c ei onto l k (by omega) small good multi with
    ⟨X,Y,_,xy,_,cells⟩|⟨A,B,C,D,ca,cb,cc,cd,cover,total,ab,ac,ad,bc,bd,dc⟩
  · obtain ⟨A,B,C,ca,cb,cc,cover,cop,limit⟩:=threeCellsOfPartition M e c k X Y xy cells
    exact SplitWindow.relax (triPrice M hs reach a e c onto entry k good A B C ca cb cc cover cop
      limit P R p3 p5) (by omega)
  · exact SplitWindow.relax (fourSeven M hs reach a e c onto entry l
      (fun u h => earlier u (by omega)) A B C D ca cb cc cd cover total ab ac ad bc bd dc
      P R E p3 p5 p7) (by omega)

set_option maxHeartbeats 1500000 in
theorem strongBelow91 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 90 (Fintype.card Q) := by
  by_cases top : 91≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact elevenFrom91 M hs a rank.le top
  have floor : (if Fintype.card Q<90 then 7920 else 7921+178*(Fintype.card Q-90))≤cap 90 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 90 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=AffinePrices.elevenTwo M hs reach ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 90 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 80≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=orbitMiddle M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  have low : 87≤Fintype.card Q := by split at floor <;> omega
  by_cases three : (Fintype.card Q-11)/4+1<v.length
  · let l:=Fintype.card Q-11-3*(v.length-1)+1
    obtain ⟨z,hz,zl⟩:=withThree M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      l (by omega) (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-4*(v.length-1)+1
  have lk : l<v.length := by split at floor <;> omega
  obtain ⟨z,hz,zl⟩:=fourBudget M hs a low reach e c ei onto entry v (by omega) bad earlier
    l lk (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom90 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 90≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 90 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongBelow91 D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms fourBudget
#print axioms strongBelow91
#print axioms elevenFrom90
end LongReturns.Window55
