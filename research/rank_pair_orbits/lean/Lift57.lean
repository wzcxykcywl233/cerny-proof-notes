import RankSplice
import FirstGate
import Late56Final
import LowerPrices
import ExtraEleven
import MidTrap
import Late57

/-! One threshold step. Only short returns on strongly connected
rank-eleven components of size 64 through N are left as a hypothesis. -/
namespace LongReturns.Window57
open Finset SaturatedRows OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Short (N : ℕ) : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ (a : α), 64≤Fintype.card Q → Fintype.card Q≤N →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11→Q) (c : Q→Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ (v : List α), ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    v.length≤(Fintype.card Q-11)/3+1 →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+(N-Fintype.card Q)≤(N-1)^2

set_option maxHeartbeats 1800000 in
theorem lift57 (N : ℕ) (lo : 74≤N) (hi : N≤77) (short : Short N)
    (next : ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
      ∀ a : α, (univ.image (fun q => M.step q a)).card≤11 → N+1≤Fintype.card Q →
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2)
    (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : N≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases high : N+1≤Fintype.card Q
  · exact next M hs a rank high
  have size : Fintype.card Q=N := by omega
  have money : 73*(N-1)≤(N-1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  let f (m : ℕ) := if m≤N then (N-1)^2-(N-m) else (m-1)^2
  rw [size]
  refine RankSplice.assemble M hs a 11 N size rank f (fun m => 73*m-354) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I inst dec D h r reach geI
    by_cases top : N+1≤Fintype.card I
    · rw [show f (Fintype.card I)=(Fintype.card I-1)^2 by unfold f;rw [if_neg (by omega)]]
      exact next D h a r.le top
    have cap : Fintype.card I≤N := by omega
    rw [show f (Fintype.card I)=(N-1)^2-(N-Fintype.card I) by unfold f;rw [if_pos cap]]
    obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first D h a 11 (by decide) r
    by_cases late : (Fintype.card I-11)/2+1<v.length
    · by_cases big : 71≤Fintype.card I
      · obtain ⟨w,hw,wl⟩:=late57 D h reach a e c entry v bad earlier (by omega) late big
        exact ⟨w,hw,by omega⟩
      obtain ⟨w,hw,wl⟩:=late56Final D h reach a e c entry v bad earlier (by omega) late geI
      exact ⟨w,hw,by omega⟩
    by_cases bot : 64≤Fintype.card I
    · by_cases mid : (Fintype.card I-11)/3+1<v.length
      · obtain ⟨w,hw,wl⟩:=Seven56.middleTrap D h a bot reach e c ei onto entry v bad earlier mid (by omega)
        exact ⟨w,hw,by omega⟩
      obtain ⟨w,hw,wl⟩:=short D h a bot cap reach e c ei onto entry v bad earlier small (by omega)
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo D h geI [a] _ r.le small
    simp only [List.length_append,List.length_cons,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  · intro I inst dec D h r geI
    by_cases big : 11≤Fintype.card I
    · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong D h big [a] r
      rw [List.length_singleton] at wl
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,wl⟩:=Prices56.ten D h geI [a] r
    rw [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · simp [f]
  · omega
  · intro m lt _
    rw [show f m=(N-1)^2-(N-m) by unfold f;rw [if_pos lt.le]]
    omega
  · intro m lt geM
    omega
  · omega

#print axioms lift57
end LongReturns.Window57
