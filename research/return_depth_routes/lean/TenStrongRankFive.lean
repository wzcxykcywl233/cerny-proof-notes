import TenRawFirstThree

/-! A ten-state strongly connected synchronizing DFA with a rank-five letter
has a reset word of length at most 81, for arbitrary original alphabet. -/
namespace TenStrongRankFive
open TenMoves Finset MulAction
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (n : Fintype.card Q=10) (f : α) (rank : (univ.image (fun q => M.step q f)).card=5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  let S := univ.image (fun q => M.step q f)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q f,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q f=e (c q) := by simp [e,c]
  have einj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,einj ((entry q).symm.trans eq)⟩
  let row (s : List α) (i : I) := c (M.evalFrom (e i) s)
  by_cases all3 : ∀ (s : List α), s.length≤3 → Function.Injective (row s)
  · let A : Set (Equiv.Perm I) := {p | ∃ s : List α, s.length≤3 ∧ ∀ i, row s i=p i}
    let H := Subgroup.closure A
    have raw (a : A) : ∃ w : List α, w.length≤4 ∧ ∀ i, M.evalFrom (e i) w=e (a.val i) := by
      obtain ⟨s,sl,h⟩ := a.property
      exact ⟨s++[f],by simp;omega,fun i => by
        simpa [DFA.evalFrom_of_append,← h,row] using entry (M.evalFrom (e i) s)⟩
    have same (s : List α) (sl : s.length≤3) (i : I) :
        row s i∈orbit H 0 ↔ i∈orbit H 0 := by
      let a := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (all3 s sl))
      have ha : a ∈ A := ⟨s,sl,fun _ => rfl⟩
      exact TenOrbitEntry.orbit_iff_apply H ⟨a,Subgroup.subset_closure ha⟩ i 0
    have full : orbit H (0:I)=Set.univ := by
      by_contra proper
      let X := (orbit H (0:I)).toFinset
      have mem (i : I) : i∈X ↔ i∈orbit H 0 := Set.mem_toFinset
      have ne : X.Nonempty := ⟨0,(mem 0).mpr (mem_orbit_self _)⟩
      have ne' : Xᶜ.Nonempty := by
        obtain ⟨i,h⟩ : ∃ i : I, i∉orbit H 0 := by by_contra! all;exact proper (Set.eq_univ_of_forall all)
        exact ⟨i,mem_compl.mpr (fun hi => h ((mem _).mp hi))⟩
      have d : Disjoint (X.image e) (Xᶜ.image e) := by
        apply disjoint_left.mpr
        intro q hl hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
        obtain ⟨j,hj,h⟩ := mem_image.mp hr
        exact (mem_compl.mp hj) ((einj h).symm ▸ hi)
      have ball := short_return_cut M reach f (X.image e) (Xᶜ.image e)
        (ne.image _) (ne'.image _) d 3
        (by
          intro q hq w hw
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
          rw [entry]
          exact mem_image.mpr ⟨row w i,(mem _).mpr ((same w hw i).mpr ((mem _).mp hi)),rfl⟩)
        (by
          intro q hq w hw
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
          rw [entry]
          exact mem_image.mpr ⟨row w i,mem_compl.mpr (fun h => (mem_compl.mp hi)
            ((mem i).mpr ((same w hw i).mp ((mem _).mp h)))),rfl⟩)
      rw [card_image_of_injective _ einj,card_image_of_injective _ einj,card_compl,Fintype.card_fin,n] at ball
      have le : X.card≤5 := by simpa using X.card_le_univ
      omega
    obtain ⟨s,sl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    have action (i : I) : M.evalFrom (e i) (s++[f])=e (row s i) := by
      simpa [DFA.evalFrom_of_append,row] using entry (M.evalFrom (e i) s)
    obtain ⟨w,q,hw,hl⟩ := FiveFamilyCover.transitive_five_returns M e A (TenOrbitEntry.crosses_of_full A 0 full)
      4 (fun p hp => raw ⟨p,hp⟩) (s++[f]) (row s) action bad
    refine ⟨f::w,⟨q,fun x => by simpa [DFA.evalFrom_cons,entry] using hw (c x)⟩,?_⟩
    simp [n] at sl
    simp only [List.length_append,List.length_nil,List.length_cons] at hl ⊢
    omega
  · by_cases all2 : ∀ (s : List α), s.length≤2 → Function.Injective (row s)
    · push Not at all3
      obtain ⟨s,sl,bad⟩ := all3
      rcases s.eq_nil_or_concat' with rfl|⟨v,z,rfl⟩
      · exact False.elim (bad (all2 [] (by simp)))
      · apply TenRawFirstThree.raw M hs n reach f e c entry all2 v _ z bad
        simp at sl;omega
    · push Not at all2
      obtain ⟨s,sl,bad⟩ := all2
      obtain ⟨w,hw,hl⟩ := small_short_entrance M hs f rank.le (f::(s++[f]))
        (TenRawFirstThree.small_image M f e c entry s bad) 79
        (Or.inr (Or.inl ⟨n,by simp;omega,rfl⟩))
      exact ⟨w,hw,by omega⟩

#print axioms strong
end TenStrongRankFive
