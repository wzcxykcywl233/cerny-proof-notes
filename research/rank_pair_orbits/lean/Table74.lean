import Pay57
import Large74

/-! Numerical choices for the portion of an exact 74-state table
with first non-injective return at depth 10 or more. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem table74 (d : ℕ) (P : ℕ → Prop) (bot : 10≤d) (top : d≤22)
    (base : P 0)
    (easy : ∀ h : ℕ, h≤28 → 33*d≤225+19*h → ¬ P h)
    (pay : ∀ t h m l H : ℕ, P t → Fits 74 d 5329 t h m l H → P h)
    (large : ∀ t h m H : ℕ,P t → LargePlan d t h m H → P h) : False := by
  by_cases small : d≤16
  · interval_cases d
    · have p6:=pay 0 6 9 2 22 base (by unfold Fits;decide)
      exact easy 6 (by decide) (by decide) p6
    · have p2:=pay 0 2 10 7 19 base (by unfold Fits;decide)
      have p8:=pay 2 8 10 1 22 p2 (by unfold Fits;decide)
      exact easy 8 (by decide) (by decide) p8
    · have p3:=pay 0 3 11 7 18 base (by unfold Fits;decide)
      have p9:=pay 3 9 11 1 21 p3 (by unfold Fits;decide)
      exact easy 9 (by decide) (by decide) p9
    · have p4:=pay 0 4 12 7 17 base (by unfold Fits;decide)
      exact easy 11 (by decide) (by decide) (large 4 11 12 20 p4 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 13 8 15 base (by unfold Fits;decide)
      have p7:=pay 4 7 13 5 17 p4 (by unfold Fits;decide)
      exact easy 13 (by decide) (by decide) (large 7 13 12 20 p7 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 14 9 14 base (by unfold Fits;decide)
      have p9:=pay 4 9 14 4 16 p4 (by unfold Fits;decide)
      exact easy 15 (by decide) (by decide) (large 9 15 12 20 p9 (by unfold LargePlan;decide))
    · have p4:=pay 0 4 15 10 15 base (by unfold Fits;decide)
      have p10:=pay 4 10 15 4 15 p4 (by unfold Fits;decide)
      exact easy 16 (by decide) (by decide) (large 10 16 13 19 p10 (by unfold LargePlan;decide))
  have four : P 4 := by
    by_cases low : d≤19
    · exact pay 0 4 14 11 0 base
        ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    exact pay 0 4 (33-d) 11 0 base
      ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  have six:=pay 4 6 14 9 0 four
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  apply easy (2*d-16) (by omega) (by omega)
  apply large 6 _ 13 0 six
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    .inl ⟨rfl,by omega⟩⟩

set_option maxHeartbeats 1100000 in
theorem fromTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (lo : 10≤v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  let d:=v.length
  let P:=fun t : ℕ => PairIn M 10 (d+67-t)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have base : P 0 := by
    apply relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  by_contra slow
  apply table74 d P lo (by omega) base
  · intro h hl cost p
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact slow ⟨w,hw,by omega⟩
  · intro t h m l H p fit
    by_contra no
    apply slow
    apply pay M hs a size reach e c ei onto entry v depth bad earlier r10 5329 t h m l H
    · rw [eq];exact fit
    · rw [show v.length+Fintype.card Q-7-t=d+67-t by omega];exact p
    · rw [show v.length+Fintype.card Q-7-h=d+67-h by omega];exact no
  intro t h m H p fit
  by_contra no
  exact slow (large74 M hs a size reach e c ei onto entry v depth bad earlier r10 eq t h m H fit p no)

#print axioms table74
#print axioms fromTen
end LongReturns.Window57
