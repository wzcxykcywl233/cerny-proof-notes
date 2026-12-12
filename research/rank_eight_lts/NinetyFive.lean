import ElevenFrom96

/-! A conditional reduction only. The 95-state, depth-29 case remains open. -/
namespace LongReturns.Boundary95
open Finset OrbitWindow SaturatedRows Window54
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Pending95 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) → Fintype.card Q=95 →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α, v.length=29 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8836

def budget (i : ℕ) := if 95 < i then cap 96 i else if i=95 then 8836 else 8835

theorem strong (pending : Pending95) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤budget (Fintype.card Q) := by
  unfold budget
  split
  · exact strongEleven M hs a rank reach ge
  rename_i upper
  have floor : 8835≤(if Fintype.card Q=95 then 8836 else 8835) := by split <;> decide
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=elevenPrimeLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤8835
  · exact ⟨w,hw,cheap.trans floor⟩
  by_cases middle : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=SplitEleven.middle M hs a (by omega) (by omega)
      reach e c ei onto entry v bad earlier middle (by omega)
    exact ⟨z,hz,by omega⟩
  have n : Fintype.card Q=95:=by omega
  have d : v.length=29:=by omega
  rw [if_pos n]
  exact pending M hs a rank reach n e c ei onto entry v d bad earlier

theorem elevenFrom95_of_pending (pending : Pending95)
    (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 95≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases large : 96≤Fintype.card Q
  · exact elevenFrom96 M hs a rank large
  have n : Fintype.card Q=95:=by omega
  rw [n]
  refine RankSplice.assemble M hs a 11 95 n rank budget (fun i=>86*i) 8836
    (fun D h => strong pending D h a) ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h k m
    obtain ⟨w,hw,wl⟩:=OddPrices.ten D h m [a] k
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo
    unfold budget
    split_ifs <;> omega
  · intro i lt lo
    omega

#print axioms strong
#print axioms elevenFrom95_of_pending
end LongReturns.Boundary95
