import RankSplice
import SevenLate
import EightLate
import FirstPrices

/-! Linear estimates on the entire automaton, including transient states. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def sevenBound (n : ℕ) := (47*n-123)/2

private theorem estimate (n d : ℕ) (ge : 7≤n) (early : (n-7)/2+1<d)
    (upper : d≤n-7+1) : price n d ((n-7)/2+1)≤ sevenBound n+1 := by
  simp only [price,lastFee,toll,radius,sevenBound]
  omega

theorem sevenStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤ sevenBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 7 (by decide) rank
  by_cases kd : (Fintype.card Q-7)/2+1<v.length
  · have tr:=full M reach e c ((Fintype.card Q-7)/2+1) (by simp;omega)
      (fun u h => earlier u (h.trans_lt kd))
    obtain ⟨w,hw,wl⟩:=late M hs reach a e c entry onto ge v bad earlier small _ kd (by omega) tr
    have := wl.trans (estimate _ _ ge kd vd)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=SevenFrontier.sevenSix M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold sevenBound;omega⟩

theorem sevenAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 7≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤ sevenBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 7 _ rfl rank sevenBound (fun m => 18*m-48) _
    (fun D h rank => sevenStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.six D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold sevenBound; omega
  · intro m lt lo; unfold sevenBound; omega
  · intro m lt lo; unfold sevenBound; omega
  · unfold sevenBound; norm_num; omega

theorem sevenSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤7) (ge : 23≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=sevenAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold sevenBound at b
  rw [show 23+j-1=j+22 by omega,show (j+22)^2=j*j+44*j+484 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms sevenAll
#print axioms sevenSquare

def eightBound (n : ℕ) := max ((73*n-244)/2) ((176*n-437)/5)

theorem eightStrong (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤eightBound (Fintype.card Q) := by
  obtain ⟨e,c,_,onto,entry,v,vd,bad,earlier,small⟩:=first M hs a 8 (by decide) rank
  by_cases kd : (Fintype.card Q-8)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=eightLinear M hs reach a e c entry v bad earlier (by omega) kd ge
    exact ⟨w,hw,by unfold eightBound;omega⟩
  obtain ⟨w,hw,wl⟩:=eightEarly M hs ge [a] _ rank.le small
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  exact ⟨w,hw,by unfold eightBound;omega⟩

theorem eightAll (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤eightBound (Fintype.card Q) := by
  refine RankSplice.assemble M hs a 8 _ rfl rank eightBound (fun m => 29*m-100) _
    (fun D h rank => eightStrong D h a rank) ?_ le_rfl ?_ ?_ ?_ ?_
  · intro I _ _ D h r m
    obtain ⟨w,hw,wl⟩:=LowWord.Reuse.seven D h m [a] r
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · unfold eightBound; omega
  · intro m lt lo; unfold eightBound; omega
  · intro m lt lo; unfold eightBound; omega
  · unfold eightBound; norm_num; omega

theorem eightSquare (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤8) (ge : 35≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,b⟩:=eightAll M hs a rank (by omega)
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le ge
  rw [hj] at b ⊢
  unfold eightBound at b
  rw [show 35+j-1=j+34 by omega,show (j+34)^2=j*j+68*j+1156 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms eightAll
#print axioms eightSquare
end LongReturns.OrbitWindow
