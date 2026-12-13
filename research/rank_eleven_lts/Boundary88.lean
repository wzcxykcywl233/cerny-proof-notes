import Projected55

/-! The next six depths. Pending88 is an explicit hypothesis. -/
namespace LongReturns.Boundary88
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven Window55
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Pending88 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) → Fintype.card Q=88 →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α, 21≤v.length → v.length≤26 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤7569

set_option maxHeartbeats 1500000 in
theorem strong88 (pending : Pending88) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 88 (Fintype.card Q) := by
  by_cases top : 89≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact Projected55.elevenFrom89 M hs a rank.le top
  have floor : (if Fintype.card Q<88 then 7568 else 7569+174*(Fintype.card Q-88))≤cap 88 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 88 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=Projected55.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 88 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 80≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=orbitMiddle M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  by_cases at88 : Fintype.card Q=88
  · obtain ⟨z,hz,zl⟩:=pending M hs a rank reach at88 e c ei onto entry v
      (by split at floor <;> omega) (by omega) bad earlier
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-3*(v.length-1)+1
  obtain ⟨z,hz,zl⟩:=withThree14 M hs a bot reach e c ei onto entry v (by omega) bad earlier
    l (by split at floor <;> omega) (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom88_of_pending (pending : Pending88) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 88≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 88 86 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strong88 pending D h a) ?_
  intro I _ _ D h k m
  obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms strong88
#print axioms elevenFrom88_of_pending
end LongReturns.Boundary88

