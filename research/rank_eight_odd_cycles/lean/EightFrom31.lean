import Threshold
import EightLedger
import Middle31
import OddPrices

/-! Rank at most eight from 31 states on all synchronizing tables. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem fit (n d K L : ℕ) (ge : 8≤n) (lk : L≤K) (pos : 1≤L)
    (phys : 2*K+L≤n-2) (window : d+L≤n-5) :
    max (freeBill n d K L) (closedBill n d K L) ≤ cap 31 n := by
  have floor : (if n<31 then 899 else 900+60*(n-31))≤cap 31 n := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 31 n (by decide) (by omega)
  apply le_trans _ floor
  simp only [freeBill,closedBill,bill,toll]
  by_cases x : L≤7 <;> split <;> omega

theorem strongEight (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 31 (Fintype.card Q) := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,r7⟩:=OrbitWindow.first M hs a 8 (by decide) rank
  by_cases late : (Fintype.card Q-8)/2+1<v.length
  · obtain ⟨l,k,lk,small,tr,two,phys,win⟩:=jointMenu M reach e c v bad earlier
      (by simpa using vd) (by simpa using late)
    simp only [Fintype.card_fin] at phys win
    obtain ⟨w,hw,wl⟩:=lateBill M hs ge a rank e c onto entry v bad l k lk
      (fun u ul => earlier u (ul.trans_lt small)) tr two
    exact ⟨w,hw,wl.trans (fit _ _ _ _ ge (by omega) (by omega) (by omega) (by omega))⟩
  obtain ⟨w,hw,wl⟩:=early M hs ge a rank.le _ r7
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 31 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have cases : (Fintype.card Q=31 ∧ 11≤v.length ∧ v.length≤12) ∨
      (Fintype.card Q=32 ∧ v.length=13) := by
    by_cases sm : Fintype.card Q<31
    · rw [cap,if_pos sm] at cheap
      omega
    have b:=line 31 (Fintype.card Q) (by decide) (by omega)
    omega
  obtain ⟨z,hz,zl⟩:=NearWindow.middle31 M hs a reach e c ei onto entry v bad earlier cases
    (finishSeven M hs ge a)
  exact ⟨z,hz,by rw [cap,if_neg (by omega)];exact zl⟩

theorem eightFrom31 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 31≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 8 31 27 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strongEight D h a) ?_
  intro I _ _ D h r m
  obtain ⟨w,hw,wl⟩:=OddPrices.seven D h m [a] r
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms fit
#print axioms strongEight
#print axioms eightFrom31
end LongReturns.Window54
