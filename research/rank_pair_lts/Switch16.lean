import Orbit73

/-! At depth 16 the last permutation radius is 15.
A swap within two steps, including the empty return, gives a ten-set
discount of 12. A later swap buys additional room in the cut bound. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar ball relax reflectHoles lateSwitch)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
private theorem swapTests (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H₀ H L : ℕ) (hl : H₀+H+1 ≤ L)
    (exit : ∀ z∈({x,y}:Finset I),
      ∃ i∈univ.erase z,∃ u : List α,u.length ≤ H₀ ∧ ret M e c u i∉univ.erase z)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (univ.image (ret M e c v)).card=10 ∧
    (∀ u : List α,u.length ≤ H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z') := by
  have qi : Fintype.card I=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card I-1) (L+v.length+3):= by rw [qi]; exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  have vr : (univ.image (ret M e c v)).card=10 := by
    have lower:=card_le_card (image_mono (ret M e c v) (subset_univ X))
    rw [card_image_iff.mpr inj] at lower
    have upper:=(univ.image (ret M e c v)).card_le_univ
    have lt : (univ.image (ret M e c v)).card≠(univ:Finset I).card:=by
      intro eq
      exact ne ((card_image_iff.mp eq) (mem_univ _) (mem_univ _) hit)
    rw [card_univ] at lt
    omega
  have test (w : List α) (wl : w.length ≤ L) :
      X.image (ret M e c w)=univ.erase x ∨ X.image (ret M e c w)=univ.erase y := by
    have ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I:=
      (congrArg (· + 1) (card_image_iff.mpr wi)).trans xc
    exact omits ne _ hit _ sz ok
  obtain ⟨i,hi,w,wl,out⟩ : ∃ i∈X,∃ w : List α,w.length ≤ H₀ ∧ ret M e c w i∉X := by
    rcases omits ne _ hit X xc inj with init|init
    · rw [init]
      exact exit x (by simp)
    rw [init]
    exact exit y (by simp)
  have diff : X≠X.image (ret M e c w) := by
    intro same
    exact out (same ▸ mem_image_of_mem (ret M e c w) hi)
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have init:=omits ne _ hit X xc inj
    have dest:=test w (by omega)
    simp only [mem_insert,mem_singleton] at hz
    grind
  refine ⟨vr,?_⟩
  intro u ul z hz
  have ch : (univ.erase z).image (ret M e c u)=univ.erase x ∨
      (univ.erase z).image (ret M e c u)=univ.erase y := by
    rcases both z hz with init|dest
    · rw [←init]
      exact test u (by omega)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact test _ (by simp;omega)
  rcases ch with h|h
  · exact ⟨x,by simp,h⟩
  exact ⟨y,by simp,h⟩

end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

set_option maxHeartbeats 5800000 in
set_option maxRecDepth 8192 in
theorem sixteen73 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (eq : Fintype.card Q=73) (lo : v.length=16)
    (multi : ¬Two M e c (v.length-1) (v.length-1))
    (small : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (hard : ∀ C, PairIn M 10 C → 1407<14*v.length+19*C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184 := by
  let d:=v.length
  let k:=d-1
  let L : ℕ := 43
  let m : ℕ := 9
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    intro p
    have := hard _ p
    omega
  by_contra slow
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  let B:Finset (Fin 11):={x,y}
  let Via (s : ℕ):= ¬Cell M e c s Bᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c s A ∧ Cell M e c s C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=Bᶜ
  have noVia (s : ℕ) (lb : 9≤ s) (ub : s≤15) (st : Invar M e c s B) : ¬Via s := by
    intro via
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit 0 (by decide) (.inl rfl) s (by omega) (by omega) (.inr ⟨st,via⟩)
    exact slow ⟨w,hw,by omega⟩
  have increase (s j : ℕ) (lb : 9≤ s) (ub : s≤11) (sj : s≤ j) (jk : j≤15)
      (fee : 63-4*s+j+1≤L) (st : Invar M e c s B) : Invar M e c j B := by
    rcases Row56.risePairAt M a e c entry (by decide) v x y ne hit s j k L sj
      (by omega) (by omega) perm st (by rw [Fintype.card_fin];exact fail) with fx|up
    case inr => exact up
    have no:=noVia s lb (by omega) st
    have out : ¬Cell M e c s Bᶜ := fun yes => no (fun neg => (neg yes).elim)
    rcases pairOrAll M reach e c ei onto s s (63-4*s) le_rfl (by omega) (by omega)
        (fun u ul => perm u (by omega)) x y ne fx st out with parts|all
    · exact (no (fun _ => parts)).elim
    obtain ⟨_,pres⟩:=allPres M a e c entry v x y ne hit (63-4*s) j L fee all fail
    apply OrbitWindow.reflect M e c j j le_rfl (fun u ul => perm u (by omega))
    intro z hz g gl
    let u:=g.val
    have ul : u.length≤ j:=gl
    have ui:=perm u (by omega)
    obtain ⟨y',hy,im⟩:=pres u ul z hz
    rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at im
    have he : ret M e c u z=y' := by
      by_contra neq
      have p : ret M e c u z∈univ.erase y':=mem_erase.mpr ⟨neq,mem_univ _⟩
      rw [←im] at p
      exact notMem_erase _ _ p
    exact show ret M e c u z∈B from he.symm ▸ hy
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    (by omega) (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact multi two.2
  have full:=increase m 15 (by decide) (by decide) (by decide) le_rfl (by decide) st
  have good (u : List α) (ul : u.length≤15):=earlier u (by omega)
  have no:=noVia 15 (by decide) le_rfl full
  have out : ¬Cell M e c 15 Bᶜ := fun yes => no (fun neg => (neg yes).elim)
  have move : ∃ w : List α,w.length≤3 ∧ ret M e c w x≠x := by
    by_contra! fixed
    exact no (pairCells M reach e c ei onto 3 15 (by decide) (by omega) good x y ne fixed full)
  have deal (q H : ℕ) (rows : (q=2 ∧ H=17) ∨ (q=3 ∧ H=16))
      (fix : q=3 → ∀ u : List α,u.length≤2 → ret M e c u x=x)
      (w : List α) (wl : w.length≤q) (swap : ret M e c w x≠x) : False := by
    have right : ret M e c w x=y := by
      have h:=(full w (by omega) x).mpr (mem_insert_self _ _)
      exact mem_singleton.mp ((mem_insert.mp h).resolve_left swap)
    have left : ret M e c w y=x := by
      have h:=(full w (by omega) y).mpr (by simp [B])
      exact (mem_insert.mp h).resolve_right (fun z =>
        ne (good w (by omega) (right.trans (mem_singleton.mp z).symm)))
    have p : PairIn M 10 ((49+q)+v.length+3) := by
      by_contra miss
      have fx:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit 15 q (49+q)
        (by omega) (by omega) (by rw [Fintype.card_fin];omega) good
        (by rw [Fintype.card_fin];exact miss)
      exact swap (fx w wl).1
    obtain ⟨vr,pres⟩:=swapTests M a e c entry v x y ne hit q H L (by omega)
      (by
        intro z hz
        rcases mem_insert.mp hz with he|he
        · rw [he]
          exact ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,w,wl,by rw [left];simp⟩
        rw [mem_singleton.mp he]
        exact ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,w,wl,by rw [right];simp⟩) fail
    have exit (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
        ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U := by
      rcases rows with fast|late
      · rcases freeLower M reach e c ei onto 15 good x y ne full out with parts|mass
        · exact (no (fun _ => parts)).elim
        by_contra! block
        have ui : Invar M e c H U := fun u ul =>
          reflectHoles _ x y ne (pres u ul) U same (fun i hi => block i hi u ul)
        have cap:=doubleCutCapacity M reach e c onto 15 H (by omega) U un up ui
        omega
      rcases pairOrDoubleExit M reach e c ei onto 2 15 H (by decide) (by omega) (by omega)
          good x y ne (fix late.1) full out pres with parts|all
      · exact (no (fun _ => parts)).elim
      exact all U un up same
    have price:=quotient9 M a e c ei entry v x y ne hit vr H pres exit _ p
    have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
      have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
        intro t ht
        obtain ⟨z,_,rfl⟩ := mem_image.mp ht
        exact mem_image.mpr ⟨c z,mem_univ _,(entry z).symm⟩
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ p _ small
    obtain ⟨f,hf,fl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank small rz _ price
    simp only [List.length_cons,List.length_append,List.length_nil] at fl zl
    exact slow ⟨f,hf,by omega⟩
  by_cases fixed : ∀ u : List α,u.length≤2 → ret M e c u x=x
  · obtain ⟨w,wl,swap⟩:=move
    exact deal 3 16 (.inr ⟨rfl,rfl⟩) (fun _ => fixed) w wl swap
  push Not at fixed
  obtain ⟨w,wl,swap⟩:=fixed
  exact deal 2 17 (.inl ⟨rfl,rfl⟩) (by intro h;omega) w wl swap

#print axioms sixteen73
end LongReturns.Window57

namespace LongReturns.Boundary73
open Finset SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse Window55 Seven56 Window57
open SplitWindow (relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def ToFifteen73 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=73 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,5≤v.length → v.length≤15 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    ¬Two M e c (v.length-1) (v.length-1) →
    (∀ C, PairIn M 10 C → 1407<14*v.length+19*C) →
    (∀ z : List α, (univ.image (fun q => M.evalFrom q z)).card≤9 →
       561<21*v.length+6*z.length ∧
       ∀ E, PairIn M 9 E → 2277<8*v.length+6*z.length+13*E) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5184

theorem fromToFifteen73 (rem : ToFifteen73) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 73≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  refine fromShorter73 ?_ M hs a rank ge
  intro α I inst dec D h b r size reach e c ei onto entry v lo hi bad earlier small multi hard nine
  by_cases low : v.length≤15
  · exact rem D h b r size reach e c ei onto entry v lo low bad earlier small multi hard nine
  exact sixteen73 D h b (by omega) reach e c ei onto entry v (by omega) bad earlier
    size (by omega) multi small hard

#print axioms fromToFifteen73
end LongReturns.Boundary73
