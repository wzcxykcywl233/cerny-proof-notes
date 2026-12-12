import ThirtyFour
import EightFrom31

/-! Close all nine stated triples and give an unconditional 34-state
price that also pays to enter a proper terminal component. -/
namespace LongReturns.Window54
open Finset OrbitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem nineBills (d K L : ℕ) (h : NearWindow.gap d K L) :
    freeBill 34 d K L≤947 ∧ closedBill 34 d K L≤985 := by
  unfold NearWindow.gap at h
  simp only [freeBill,closedBill,bill,toll]
  omega

theorem nineCases (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8) (n : Fintype.card Q=34)
    (e : Fin 8→Q) (c : Q→Fin 8) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l k : ℕ) (lk : l≤k) (kd : k<v.length) (tr : Trans M e c k) (two : Two M e c l k)
    (gap : NearWindow.gap v.length (k+1) (l+1)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤985 := by
  obtain ⟨w,hw,wl⟩:=lateBill M hs (by omega) a rank e c onto entry v bad l k lk
    (fun u ul => earlier u (ul.trans_lt kd)) tr two
  rw [n] at wl
  obtain ⟨x,y⟩:=nineBills _ _ _ gap
  exact ⟨w,hw,by omega⟩

private theorem strong34 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (n : Fintype.card Q=34) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1030 := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,r7⟩:=OrbitWindow.first M hs a 8 (by decide) rank
  by_cases late : 14<v.length
  · obtain ⟨l,k,lk,small,tr,two,phys,win⟩:=jointMenu M reach e c v bad earlier
      (by simpa using vd) (by simp;omega)
    simp only [Fintype.card_fin] at phys win
    obtain ⟨w,hw,wl⟩:=lateBill M hs (by omega) a rank e c onto entry v bad l k lk
      (fun u ul => earlier u (ul.trans_lt small)) tr two
    simp only [freeBill,closedBill,bill,toll] at wl
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=early M hs (by omega) a rank.le _ r7
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

theorem at34 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (n : Fintype.card Q=34) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1030 := by
  refine RankSplice.assemble M hs a 8 34 n rank
    (fun m => if m=34 then 1030 else cap 31 m) (fun m => 27*m) 1030 ?_ ?_
    (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h r reach ge
    split
    · exact strong34 D h a r reach (by assumption)
    · exact strongEight D h a r reach ge
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=OddPrices.seven D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro m lt _
    have top:=Nat.pow_le_pow_left (show m-1≤32 by omega) 2
    unfold cap
    split_ifs <;> omega
  · intro m lt _
    omega
#print axioms nineCases
#print axioms at34
end LongReturns.Window54
