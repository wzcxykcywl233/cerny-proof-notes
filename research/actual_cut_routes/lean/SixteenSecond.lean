import RawFiveMenu
import SixteenFinish
import SparseGate

/-! After a rank-five original word of length at most seven, separate an
immediate four-point entrance, the transitive five-point circle of returns,
and the first singular two-pool boundary. -/
namespace SixteenSecond
open Finset PoolRows TwoPoolPartition

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (six : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=16)
    (reach : ∀ x y,∃ u : List α,M.evalFrom x u=y) (t : List α) (tl : t.length≤7)
    (rank : (univ.image (fun q => M.evalFrom q t)).card≤5) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤225 := by
  classical
  by_cases low : (univ.image (fun q => M.evalFrom q t)).card≤4
  · exact SixteenFinish.four M hs a six n t (by omega) low
  let S := univ.image (fun q => M.evalFrom q t)
  let J := Fin 5
  have rc : S.card=5 := by dsimp [S];omega
  let ix : S ≃ J := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rc)
  let e (i : J) : Q := (ix.symm i).val
  let c (q : Q) : J := ix ⟨M.evalFrom q t,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q t=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases five : ∀ w : List α,w.length≤5 → Function.Injective (row M e c w)
  swap
  · push Not at five
    obtain ⟨v,vl,bad⟩ := five
    obtain ⟨u,rank4,ul⟩ := BoundaryOutput.enter M e c t entry _ _ (PhysicalCut.castRow M e c t entry v 5 vl)
    have cap := (univ.image (row M e c v)).card_le_univ
    have sm : (univ.image (row M e c v)).card≠(univ : Finset J).card := by
      intro eq;exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    simp [J] at cap sm
    exact SixteenFinish.four M hs a six n u (by omega) (by omega)
  by_cases all6 : ∀ w : List α,w.length≤6 → Function.Injective (row M e c w)
  · obtain ⟨w,hw,b⟩ := RawFiveMenu.exactMenu M hs reach e c ei onto t entry 6 3 1 1 (by decide) (by omega) (by omega)
      all6 (by omega) (by omega) (by omega)
    exact ⟨t++w,hw,by simp;omega⟩
  push Not at all6
  obtain ⟨v,vl,bad⟩ := all6
  by_cases full : ∀ i : J,MulAction.orbit (Subgroup.closure (gen M e c 5)) i=Set.univ
  · obtain ⟨w,hw,b⟩ := RawFiveMenu.ordinary M e c t entry 5 full v bad
    exact ⟨w,hw,by omega⟩
  have call := SparseGate.boundary M reach e c ei onto t entry 2 5 (by decide)
    (by simp [J,n]) (by simp [J,n]) (by simp [J,n]) five full v vl bad
  exact SixteenFinish.fiveCut M hs a six n _ tl (by simpa [J,n] using call)

#print axioms reset
end SixteenSecond
