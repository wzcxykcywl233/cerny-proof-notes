import RankSplice
import NineTenLate
import FirstPrices

/-! Linear estimates on the entire automaton, including transient states. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def nineBound (n : ℕ) := max ((110*n-450)/2) ((267*n-876)/5)

theorem nineStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=9)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤nineBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 9 (by decide) rank
  by_cases kd : (Fintype.card Q-9)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=nineLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold nineBound;omega⟩
  obtain ⟨w,hw,wl⟩:=nineEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold nineBound;omega⟩

theorem nineAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤nineBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 9 _ rfl rank nineBound (fun m => 44*m-182) _
    (fun D h rank => nineStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.eight D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold nineBound; omega
  · intro m lt lo; unfold nineBound; omega
  · intro m lt lo; unfold nineBound; omega
  · unfold nineBound; norm_num; omega

theorem nineSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤9) (ge : 53≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=nineAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold nineBound at b
  rw [show 53+j-1=j+52 by omega,show (j+52)^2=j*j+104*j+2704 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms nineAll
#print axioms nineSquare

def tenBound (n : ℕ) := max ((161*n-776)/2) ((387*n-1543)/5)

theorem tenStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤tenBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 10 (by decide) rank
  by_cases kd : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold tenBound;omega⟩
  obtain ⟨w,hw,wl⟩:=tenEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold tenBound;omega⟩

set_option maxRecDepth 4096 in
theorem tenAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤tenBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 10 _ rfl rank tenBound (fun m => 66*m-324) _
    (fun D h rank => tenStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.nine D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold tenBound; omega
  · intro m lt lo; unfold tenBound; omega
  · intro m lt lo; unfold tenBound; omega
  · unfold tenBound; norm_num; omega

theorem tenSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=tenAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold tenBound at b
  rw [show 78+j-1=j+77 by omega,show (j+77)^2=j*j+154*j+5929 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms tenAll
#print axioms tenSquare
end LongReturns.OrbitWindow
