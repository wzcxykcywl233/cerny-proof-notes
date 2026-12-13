import Linear57

/-! A single lift, avoiding the intermediate thresholds.
The linear estimate at 77 also covers every larger component. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 2800000 in
theorem component74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun x => M.step x a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Window54.cap 74 (Fintype.card Q) := by
  let n:=Fintype.card Q
  have floor : (if n<74 then 5328 else 5329+146*(n-74))≤Window54.cap 74 (Fintype.card Q) := by
    split
    · rename_i h
      rw [Window54.cap,if_pos h]
      decide
    · exact Window54.line 74 n (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (n-11)/2+1<v.length
  · by_cases big : 71≤n
    · obtain ⟨w,hw,wl⟩:=late57 M hs reach a e c entry v bad earlier (by omega) late big
      exact ⟨w,hw,by split at floor <;> omega⟩
    obtain ⟨w,hw,wl⟩:=late56Final M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  by_cases low : n<64
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs ge [a] _ rank.le small
    simp only [List.length_append,List.length_cons,List.length_nil] at wl
    exact ⟨w,hw,by split at floor <;> omega⟩
  have large : 64≤n:=by omega
  by_cases mid : (n-11)/3+1<v.length
  · obtain ⟨w,hw,wl⟩:=middleTrap M hs a large reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨w,hw,by split at floor <;> omega⟩
  have early : v.length≤(n-11)/3+1:=by omega
  by_cases last : n≤74
  · obtain ⟨w,hw,wl⟩:=short74 M hs a large last reach e c ei onto entry v bad earlier small early
    norm_num at wl
    exact ⟨w,hw,by split at floor <;> omega⟩
  by_cases next : n=75
  · obtain ⟨w,hw,wl⟩:=short75 M hs a large next.le reach e c ei onto entry v bad earlier small early
    norm_num at wl
    rw [Window54.cap,if_neg (by omega),show Fintype.card Q=75 from next]
    exact ⟨w,hw,by norm_num;omega⟩
  apply linearShort M hs a large reach e c ei onto entry v early bad earlier small
  by_cases sm : n=76
  · left
    refine ⟨sm.le,?_⟩
    rw [Window54.cap,if_neg (by omega),show Fintype.card Q=76 from sm]
    decide
  have up:=Window54.line 77 n (by decide) (by omega)
  rw [Window54.cap,if_neg (by omega)] at up
  right
  rw [Window54.cap,if_neg (by omega)]
  exact ⟨by omega,by omega⟩

theorem direct74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun x => M.step x a)).card≤11)
    (ge : 74≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  let n:=Fintype.card Q
  have floor:=Window54.line 74 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (by omega)] at floor
  refine RankSplice.assemble M hs a 11 (Fintype.card Q) rfl rank (Window54.cap 74) (fun m => 73*m-354) _
    (fun D h => component74 D h a) ?_ ?_ ?_ ?_ ?_ ?_
  · intro I inst dec D h r geI
    by_cases big : 11≤Fintype.card I
    · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong D h big [a] r
      rw [List.length_singleton] at wl
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,wl⟩:=Prices56.ten D h geI [a] r
    rw [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · rw [Window54.cap,if_neg (by omega)]
  · omega
  · intro m lt pos
    rw [Window54.cap]
    split
    · omega
    · have e : (m-1)^2 < (Fintype.card Q-1)^2 := by
        have l : m-1<Fintype.card Q-1 := by omega
        nlinarith
      omega
  · intro m lt pos
    omega
  · omega

#print axioms component74
#print axioms direct74
end LongReturns.Window57
