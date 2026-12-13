import Boundary78
import Tail78

/-! Four of the seven depths at 78 states are paid. Only 17, 18, 19
remain as an explicit hypothesis. -/
namespace LongReturns.Boundary78
open Finset SaturatedRows OrbitWindow ChromaticFive Window54 SplitEleven Window55 Seven56
open LowWord.Reuse
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 2500000 in
theorem lastFour (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=78)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (lo : 20≤v.length) (hi : v.length≤23)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (small : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5921 := by
  let d:=v.length
  let k:=d-1
  let l:=71-3*d
  have perm (u : List α) (h : u.length≤k) := earlier u (by omega)
  by_cases good : PairIn M 10 (d+65)
  · exact tail78 M hs a size reach e c ei onto entry v lo hi bad earlier 6 (.inr rfl)
      (relax good (by omega)) (by intro h;omega)
  have hit : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,eq,ne⟩:=bad
    exact ⟨x,y,ne,eq⟩
  obtain ⟨x,y,ne,eq⟩:=hit
  have no : ¬PairIn M (Fintype.card (Fin 11)-1) (62+v.length+3) := by
    rw [Fintype.card_fin,show 62+v.length+3=d+65 by omega]
    exact good
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne eq k l 62
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm no
  have fx (u : List α) (h : u.length≤l) := (fixed u h).1
  have fy (u : List α) (h : u.length≤l) := (fixed u h).2
  have p10:=start M hs _ 10 (by decide) (by omega) small
  refine tail78 M hs a size reach e c ei onto entry v lo hi bad earlier 0 (.inl rfl)
    (relax p10 (by simp only [List.length_cons,List.length_append,List.length_nil];omega)) ?_
  intro _ multi B bl p3
  have cell:=nineCell M reach e c ei onto l k (by omega) (by omega) perm multi x y ne fx fy
  have cheap : Cheap M B (e x) (e y) := by
    refine ⟨v++[a],by simp;omega,?_⟩
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.step _ a=M.step _ a
    rw [entry,entry]
    exact congrArg e eq
  exact relax (starPair M hs reach a e c onto entry l x y ne fx cell B p3 cheap) (by omega)

def FirstThree : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=78 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,17≤v.length → v.length≤19 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5929

theorem finish78 (first : FirstThree) : Pending78 := by
  intro α Q inst dec M hs a rank size reach e c ei onto entry v lo hi bad earlier small
  by_cases low : v.length≤19
  · exact first M hs a rank size reach e c ei onto entry v lo low bad earlier small
  obtain ⟨w,hw,wl⟩:=lastFour M hs a size reach e c ei onto entry v (by omega) hi bad earlier small
  exact ⟨w,hw,by omega⟩

theorem from78 (first : FirstThree) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  elevenFrom78 (finish78 first) M hs a rank ge

#print axioms lastFour
#print axioms finish78
#print axioms from78
end LongReturns.Boundary78
