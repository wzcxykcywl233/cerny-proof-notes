import Splice73
import Below73
import Boundary73

/-! A sufficient residual problem on exactly 73 states.
No hypothesis concerns a proper terminal component. -/
namespace LongReturns.Boundary73
open Finset SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse Window55 Seven56 Window57
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Remaining73 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=73 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,5≤v.length → v.length≤19 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    ¬Two M e c (v.length-1) (v.length-1) →
    (∀ C, PairIn M 10 C → 1407<14*v.length+19*C) →
    (∀ z : List α, (univ.image (fun q => M.evalFrom q z)).card≤9 →
       561<21*v.length+6*z.length ∧
       ∀ E, PairIn M 9 E → 2277<8*v.length+6*z.length+13*E) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184

set_option maxHeartbeats 3500000 in
theorem fromRemaining73 (rem : Remaining73) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 73≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases high : 74≤Fintype.card Q
  · exact elevenFrom74 M hs a rank high
  have size : Fintype.card Q=73 := by omega
  rw [size]
  refine RankSplice.assemble M hs a 11 73 size rank (Window54.cap 73) (fun m => 73*m-354) _
    ?_ ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I inst dec D h r reach geI
    by_cases top : 74≤Fintype.card I
    · rw [Window54.cap,if_neg (by omega)]
      exact elevenFrom74 D h a r.le top
    have cap : Fintype.card I≤73 := by omega
    have floor : 5183≤Window54.cap 73 (Fintype.card I) := by
      rw [Window54.cap]
      split
      · decide
      · rw [show Fintype.card I=73 by omega];decide
    obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first D h a 11 (by decide) r
    by_cases late : (Fintype.card I-11)/2+1<v.length
    · by_cases big : 70≤Fintype.card I
      · obtain ⟨w,hw,wl⟩:=late70 D h reach a e c entry v bad earlier (by omega) late big
        exact ⟨w,hw,by omega⟩
      obtain ⟨w,hw,wl⟩:=late56Final D h reach a e c entry v bad earlier (by omega) late geI
      exact ⟨w,hw,by omega⟩
    by_cases mid : (Fintype.card I-11)/3+1<v.length
    · by_cases big : 64≤Fintype.card I
      · obtain ⟨w,hw,wl⟩:=middleTrap D h a big reach e c ei onto entry v bad earlier mid (by omega)
        exact ⟨w,hw,by omega⟩
      by_cases edge : Fintype.card I=63
      · obtain ⟨w,hw,wl⟩:=middle63 D h a edge.ge reach e c ei onto entry v bad earlier mid (by omega)
        exact ⟨w,hw,by omega⟩
      obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo D h geI [a] _ r.le small
      simp only [List.length_append,List.length_cons,List.length_nil] at wl
      exact ⟨w,hw,by omega⟩
    have depth : v.length≤(Fintype.card I-11)/3+1:=by omega
    by_cases easy : 33*v.length+73*Fintype.card I≤5481
    · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo D h geI [a] _ r.le small
      simp only [List.length_append,List.length_cons,List.length_nil] at wl
      exact ⟨w,hw,by omega⟩
    by_cases below : Fintype.card I≤72
    · apply Exists.imp (fun w hw => And.intro hw.1 (Nat.le_trans hw.2 floor) :
          ∀ w : List α,D.IsSynchronizingWord w ∧ w.length≤5183 →
          D.IsSynchronizingWord w ∧ w.length≤Window54.cap 73 (Fintype.card I))
      by_cases lo : 10≤v.length
      · exact fromTen72 D h a (by omega) reach e c ei onto entry v depth bad earlier small
          (by omega) below lo
      exact bottom72 D h a (by omega) reach e c ei onto entry v depth bad earlier small
        (by omega) (by omega)
    have full : Fintype.card I=73:=by omega
    rw [full]
    change ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤5184
    by_cases highD : 20≤v.length
    · exact lastTwo73 D h a full reach e c ei onto entry v highD (by omega) bad earlier small
    by_cases two : Two D e c (v.length-1) (v.length-1)
    · have p:=start D h _ 10 (by decide) (by omega) small
      refine tail73 D h a full reach e c ei onto entry v (by omega) (by omega) bad earlier
        0 (.inl rfl) (relax p (by simp only [List.length_cons,List.length_append,List.length_nil];omega)) ?_
      exact fun _ no => (no two).elim
    by_contra slow
    apply slow
    refine rem D h a r full reach e c ei onto entry v (by omega) (by omega) bad earlier small two ?_ ?_
    · intro C p
      obtain ⟨w,hw,wl⟩:=Prices56.withTen56 D h geI [a] _ r.le small C p
      simp only [List.length_append,List.length_cons,List.length_nil] at wl
      by_contra! fast
      exact slow ⟨w,hw,by omega⟩
    intro z rz
    constructor
    · obtain ⟨w,hw,wl⟩:=Prices56.threeWords D h geI [a] _ z r.le small rz
      simp only [List.length_append,List.length_cons,List.length_nil] at wl
      by_contra! fast
      exact slow ⟨w,hw,by omega⟩
    intro E p
    obtain ⟨w,hw,wl⟩:=Prices56.nineCosts D h geI [a] _ z r.le small rz E p
    simp only [List.length_append,List.length_cons,List.length_nil] at wl
    by_contra! fast
    exact slow ⟨w,hw,by omega⟩
  · intro I inst dec D h r geI
    by_cases big : 11≤Fintype.card I
    · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong D h big [a] r
      rw [List.length_singleton] at wl
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,wl⟩:=Prices56.ten D h geI [a] r
    rw [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro m lt _
    rw [Window54.cap,if_pos lt]
    decide
  · intro m lt _
    norm_num
    omega

#print axioms fromRemaining73
end LongReturns.Boundary73

