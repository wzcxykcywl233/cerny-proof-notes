import RankReuse
import DistanceLayers

/-!
# A necessary configuration at 27 states for a rank-seven letter

Uses the section 52 matching estimate and the section 51 distance-layer
bound. The rank-six and rank-seven words are independent. No assumption
of strong connectivity is needed.
-/
namespace LongReturns.SevenFrontier
open Finset ChromaticFive LowWord.Reuse SaturatedRows LateFrontier
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem extendImage (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

theorem sevenSix (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7 ≤ Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ 7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card ≤ 6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 11*u6.length + 8*b.length + 18*Fintype.card Q - 64 := by
  have p6 := start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5, l5, r5⟩ := extendImage M 6 _ p6 u6 r6
  have p5 := reuse M hs b 5 7 4 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4, l4, r4⟩ := extendImage M 5 _ p5 u5 r5
  have p4 := reuse M hs b 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) rank _ p5
  have p3 := reuse M hs u6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w, hw, wl⟩ := SixPrice.finish M hs (by omega) u4 r4 _ _ p4 p3
  exact ⟨w, hw, by omega⟩

/-- Only the extremal price of the first drop can survive. -/
theorem shortSix (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q = 27)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card ≤ 7)
    (u : List α) (r : (univ.image (fun q => M.evalFrom q u)).card ≤ 6)
    (len : u.length ≤ 22) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 672 := by
  obtain ⟨w, hw, wl⟩ := sevenSix M hs (by omega) [a] u rank r
  simp only [List.length_singleton] at wl
  exact ⟨w, hw, by omega⟩

private theorem sixImage {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : Fin 7 → Q) (c : Q → Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6 := by
  let s (i : Fin 7) := c (M.evalFrom (e i) v)
  have sz : (univ.image s).card≤6 := by
    have ub := (univ.image s).card_le_univ
    by_contra! big
    have eq : (univ.image s).card=(univ : Finset (Fin 7)).card := by simp at ub ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (a::(v++[a]))) ⊆ (univ.image s).image e := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨s (c p),mem_image_of_mem _ (mem_univ _),by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,s]⟩
  exact (card_le_card sub).trans (card_image_le.trans sz)

/-- In a putative counterexample every rank-seven letter has first
collision depth 21, with no split arrival among the first 20 layers. -/
theorem necessary (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q = 27)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card = 7)
    (slow : ¬∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 676) :
    ∃ (e : Fin 7 → Q) (c : Q → Fin 7), Function.Injective e ∧ Function.Surjective c ∧
      (∀ q, M.step q a = e (c q)) ∧
      (∀ u : List α, u.length ≤ 20 → Function.Injective (ret M e c u)) ∧
      (∃ v : List α, v.length = 21 ∧ ¬Function.Injective (ret M e c v) ∧
        (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card ≤ 6) ∧
      (∀ j, j < 20 → Uniform M e j) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact rank)
  let e (i : Fin 7) := (ix.symm i).val
  let c (q : Q) := ix ⟨M.step q a, mem_image.mpr ⟨q, mem_univ _, rfl⟩⟩
  have entry (q : Q) : M.step q a = e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun _ _ h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q, _, eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q, ei ((entry q).symm.trans eq)⟩
  have good (u : List α) (ul : u.length ≤ 20) : Function.Injective (ret M e c u) := by
    by_contra bad
    obtain ⟨w, hw, wl⟩ := shortSix M hs n a rank.le _
      (sixImage M a e c entry u bad) (by simp; omega)
    exact slow ⟨w, hw, by omega⟩
  obtain ⟨v, vl, bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have late : ¬v.length ≤ 20 := fun le => bad (good _ le)
  have len : v.length = 21 := by simp [n] at vl; omega
  refine ⟨e,c,ei,onto,entry,good,⟨v,len,bad,sixImage M a e c entry v bad⟩,?_⟩
  have total := LateFrontier.plain M e c onto 20 good ⟨v,bad⟩
  simp only [n, Fintype.card_fin] at total
  intro j hj
  by_contra split
  have pos : 0 < losses M e 20 :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, split⟩⟩
  omega

#print axioms sevenSix
#print axioms shortSix
#print axioms necessary
end LongReturns.SevenFrontier
