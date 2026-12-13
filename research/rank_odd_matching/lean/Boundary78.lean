import ElevenFrom79

/-! The rank-eleven boundary at 78 states. Pending78 remains an input.
The 77-state component needs a separate estimate, proved here. -/
namespace LongReturns.Boundary78
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven Window55 Seven56
open LowWord.Reuse
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Pending78 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=78 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,17≤v.length → v.length≤23 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5929

set_option maxHeartbeats 2500000 in
theorem terminal77 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=77)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (lo : 19≤v.length) (hi : v.length≤23)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (small : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5928 := by
  let d:=v.length
  let k:=d-1
  let l:=70-3*d
  have perm (u : List α) (h : u.length≤k) := earlier u (by omega)
  by_cases good : PairIn M 10 (d+68)
  · have price:=rebate M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
      2 (by decide) (relax good (by omega)) (12*(l+1)) (by
        intro _ multi P R _ _ p3 p5
        exact thirdPrice M hs a reach e c ei onto entry v earlier l (by omega)
          (by omega) multi P R p3 p5) (by omega)
    obtain ⟨w,hw,wl⟩:=price
    exact ⟨w,hw,by omega⟩
  have hit : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,eq,ne⟩:=bad
    exact ⟨x,y,ne,eq⟩
  obtain ⟨x,y,ne,eq⟩:=hit
  have no : ¬PairIn M (Fintype.card (Fin 11)-1) (65+v.length+3) := by
    rw [Fintype.card_fin,show 65+v.length+3=d+68 by omega]
    exact good
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne eq k l 65
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm no
  have fx (u : List α) (h : u.length≤l) := (fixed u h).1
  have fy (u : List α) (h : u.length≤l) := (fixed u h).2
  have p10:=start M hs _ 10 (by decide) (by omega) small
  have price:=rebate M hs a (by omega) reach e c ei onto entry v (by omega) bad earlier
    0 (by decide) (relax p10 (by simp only [List.length_cons,List.length_append,List.length_nil];omega)) 0
    (by
      intro _ multi B C bl cl p3 _
      have cell:=nineCell M reach e c ei onto l k (by omega) (by omega) perm multi x y ne fx fy
      have cheap : Cheap M B (e x) (e y) := by
        refine ⟨v++[a],by simp;omega,?_⟩
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
        change M.step _ a=M.step _ a
        rw [entry,entry]
        exact congrArg e eq
      exact relax (starPair M hs reach a e c onto entry l x y ne fx cell B p3 cheap) (by omega))
    (by omega)
  obtain ⟨w,hw,wl⟩:=price
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1500000 in
theorem strong78 (pending : Pending78) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap 78 (Fintype.card Q) := by
  by_cases top : 79≤Fintype.card Q
  · rw [cap,if_neg (by omega)]
    exact elevenFrom79 M hs a rank.le top
  have floor : (if Fintype.card Q<78 then 5928 else 5929+154*(Fintype.card Q-78))≤cap 78 (Fintype.card Q) := by
    split
    · rename_i h
      rw [cap,if_pos h];decide
    · exact line 78 _ (by decide) (by omega)
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 11 (by decide) rank
  by_cases late : (Fintype.card Q-11)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=late56Final M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by split at floor <;> omega⟩
  obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤cap 78 (Fintype.card Q)
  · exact ⟨w,hw,cheap⟩
  have bot : 64≤Fintype.card Q := by split at floor <;> omega
  by_cases mid : (Fintype.card Q-11)/3+1<v.length
  · obtain ⟨z,hz,zl⟩:=middleDouble M hs a bot reach e c ei onto entry v bad earlier mid (by omega)
    exact ⟨z,hz,by split at floor <;> omega⟩
  by_cases exact78 : Fintype.card Q=78
  · obtain ⟨z,hz,zl⟩ := pending M hs a rank exact78 reach e c ei onto entry v
      (by split at floor <;> omega) (by omega) bad earlier small
    exact ⟨z,hz,by split at floor <;> omega⟩
  by_cases exact77 : Fintype.card Q=77
  · obtain ⟨z,hz,zl⟩:=terminal77 M hs a exact77 reach e c ei onto entry v
      (by split at floor <;> omega) (by omega) bad earlier small
    exact ⟨z,hz,by split at floor <;> omega⟩
  let l:=Fintype.card Q-11-3*(v.length-1)+1
  obtain ⟨z,hz,zl⟩:=Seven56.withThreePlus M hs a bot reach e c ei onto entry v (by omega) bad earlier
    l (by split at floor <;> omega) (by omega)
  exact ⟨z,hz,by split at floor <;> omega⟩

theorem elevenFrom78 (pending : Pending78) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine liftRank M hs a 11 78 76 rank ge (by decide) (by decide) (by decide) (by decide)
    (fun D h => strong78 pending D h a) ?_
  intro I _ _ D h k m
  by_cases big : 11≤Fintype.card I
  · obtain ⟨w,hw,wl⟩:=Prices56.tenWide D h big [a] k
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=Prices56.ten D h m [a] k
  simp only [List.length_singleton] at wl
  exact ⟨w,hw,by omega⟩

#print axioms terminal77
#print axioms strong78
#print axioms elevenFrom78
end LongReturns.Boundary78
