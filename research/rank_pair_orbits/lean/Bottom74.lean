import SmallNine
import Pay57

/-! The bottom three depths use the possibility of testing both
holes after a swap. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 2200000 in
theorem bottom74 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=74) (hi : v.length≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
  let d:=v.length
  let k:=d-1
  let L:=if d=7 then 63 else if d=8 then 61 else 60
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have ten : PairIn M 10 (d+67) := by
    apply relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have easy (C : ℕ) (cost : 14*d+19*C≤1498) (p : PairIn M 10 C) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5329 := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases first : d≤6
  · exact easy _ (by omega) ten
  have rows : (k=6 ∧ L=63) ∨ (k=7 ∧ L=61) ∨ (k=8 ∧ L=60) := by
    unfold L
    split
    · omega
    split <;> omega
  by_cases fail : PairIn M 10 (L+v.length+3)
  · exact easy _ (by omega) fail
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit k 3 L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have fx (u : List α) (ul : u.length≤3) := (fixed u ul).1
  have st : Invar M e c k {x,y}:=Row56.dynamicPair M reach a e c onto entry (by decide)
    v x y ne hit k L (by omega) (by rw [Fintype.card_fin];omega) perm
    (fun u ul => fixed u (by omega)) fail
  by_cases via : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ
  · obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth
      bad earlier x y ne hit 0 (by decide) (.inl rfl) k (by omega) (by omega) (.inr ⟨st,via⟩)
    exact ⟨w,hw,by omega⟩
  have no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ :=
    fun yes => via (fun neg => (neg yes).elim)
  rcases smallNine M reach a e c ei onto entry v x y ne hit k L eq rows perm st no fx fail _ ten
    with parts|price
  · exact (via (fun _ => parts)).elim
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

#print axioms bottom74
end LongReturns.Window57
