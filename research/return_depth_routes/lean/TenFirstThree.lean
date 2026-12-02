import TenOrbitCuts

/-! The hard first-three-letter collision case, entirely from a canonical
ten-state table. No representative orbits, physical edge family, or merging
words are supplied as inputs. -/
namespace TenFirstThree
open TenMoves TenOrbitEntry TenCrossBudget MulAction Finset

theorem canonical {α : Type*} (M : DFA α Point) (hs : M.IsSynchronizing)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (f : α) (c : I → I) (shape : c=doubles ∨ c=uneven) (ρ : Equiv.Perm I)
    (entry : ∀ q, M.step q f=reps (ρ (extend c q)))
    (short : ∀ (v : List α), v.length≤2 →
      Function.Injective (fun i => extend c (M.evalFrom (reps (ρ i)) v)))
    (v : List α) (vl : v.length ≤ 2) (z : α)
    (bad : ¬ Function.Injective (fun i => extend c (M.evalFrom (reps (ρ i)) (v++[z])))) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  let e (i : I) := reps (ρ i)
  have einj : Function.Injective e := by
    intro i j h
    exact ρ.injective (by simpa [e] using congrArg (extend c) h)
  let row (s : List α) (i : I) := extend c (M.evalFrom (e i) s)
  let A : Set (Equiv.Perm I) := {p | ∃ s : List α, s.length≤2 ∧ ∀ i, row s i=p i}
  let H := Subgroup.closure A
  have raw (a : A) : ∃ w : List α, w.length≤3 ∧ ∀ i, M.evalFrom (e i) w=e (a.val i) := by
    obtain ⟨s,sl,h⟩ := a.property
    refine ⟨s++[f],by simp;omega,fun i => ?_⟩
    simp only [DFA.evalFrom_of_append,DFA.evalFrom_cons,DFA.evalFrom_nil]
    change M.step _ f=e (a.val i)
    rw [entry,←h]
  have lift (s : List α) (sl : s.length≤2) : ∃ g : H, ∀ i, row s i=g.val i := by
    let a := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (short s sl))
    have ha : a ∈ A := ⟨s,sl,fun _ => rfl⟩
    exact ⟨⟨a,Subgroup.subset_closure ha⟩,fun _ => rfl⟩
  have same (s : List α) (sl : s.length≤2) (i j) : row s i ∈ orbit H j ↔ i∈orbit H j := by
    obtain ⟨g,act⟩ := lift s sl
    rw [act];exact orbit_iff_apply H g i j
  let t := (v++[z])++[f]
  let u := f::t
  have tl : t.length≤4 := by simp [t];omega
  have ul : u.length≤5 := by simp only [u,List.length_cons];omega
  have endrow (i) : M.evalFrom (e i) t=e (row (v++[z]) i) := by
    simp only [t,DFA.evalFrom_of_append,DFA.evalFrom_cons,DFA.evalFrom_nil]
    simpa [e,row,DFA.evalFrom_of_append] using entry (M.step (M.evalFrom (e i) v) z)
  have bad' : ¬ Function.Injective (row (v++[z])) := bad
  have small : (univ.image (row (v++[z]))).card ≤ 4 := by
    have bound := (univ.image (row (v++[z]))).card_le_univ
    by_contra! big
    have eq : (univ.image (row (v++[z]))).card = (univ : Finset I).card := by simp at bound ⊢;omega
    exact bad' (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q u) ⊆ (univ.image (row (v++[z]))).image e := by
    intro q hq; obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨extend c p,mem_univ _,rfl⟩,by
      simp only [u,DFA.evalFrom_cons,entry];exact (endrow _).symm⟩
  have ur := (card_le_card sub).trans (card_image_le.trans small)
  by_cases cross : FiveFamilyCover.Crosses A
  · obtain ⟨w,q,reset,wl⟩ := FiveFamilyCover.transitive_five_returns M e A cross 3
      (fun p hp => raw ⟨p,hp⟩) t (row (v++[z])) endrow bad'
    exact ⟨f::w,⟨q,fun r => by simp only [DFA.evalFrom_cons,entry];exact reset _⟩,
      by simp only [List.length_cons];omega⟩
  unfold Function.Injective at bad'
  push Not at bad'
  obtain ⟨x,y,hit,ne⟩ := bad'
  have pe : ∀ a b, extend c a=extend c b ↔ M.step a f=M.step b f := by
    intro a b; rw [entry,entry];exact ⟨congrArg e,fun h => einj h⟩
  have one (a : α) : Function.Injective (fun i => extend c (M.step (reps i) a)) := by
    intro i j h
    have eq : row [a] (ρ.symm i)=row [a] (ρ.symm j) := by simpa [row,e] using h
    exact ρ.symm.injective (short [a] (by simp) eq)
  let p := M.evalFrom (e x) v
  let q := M.evalFrom (e y) v
  have pq : extend c p ≠ extend c q := fun h => ne (short v vl h)
  have collide : M.step (M.step p z) f=M.step (M.step q z) f := (pe _ _).mp
    (by simpa [row,p,q,DFA.evalFrom_of_append] using hit)
  rcases raw_axis_dichotomy M hs u ul ur f c shape pe one z p q pq collide with done|cuts
  · exact done
  have proper : orbit H x ≠ Set.univ := fun full => cross (crosses_of_full A x full)
  have split (j : I) (proper' : orbit H j ≠ Set.univ) : (x∈orbit H j) ≠ (y∈orbit H j) := by
    let side (k : I) := decide (k∈orbit H j)
    obtain ⟨out,hout⟩ : ∃ k, k∉orbit H j := by
      by_contra! all;exact proper' (Set.eq_univ_of_forall all)
    have non (a i) : side (extend c (M.step (reps i) a))=side i := by
      have h1 := same [a] (by simp) (ρ.symm i) j
      have h0 := same [] (by simp) (ρ.symm i) j
      have eq : (extend c (M.step (reps i) a)∈orbit H j) ↔ i∈orbit H j :=
        (by simpa [row,e] using (h1.trans h0.symm))
      simp only [side,eq]
    have zcut := cuts side ⟨out,by simp [side,hout]⟩ ⟨j,by simp [side,mem_orbit_self]⟩ non
    intro h
    have h' : (extend c p ∈ orbit H j) ↔ (extend c q ∈ orbit H j) :=
      (same v vl x j).trans ((Iff.of_eq h).trans (same v vl y j).symm)
    apply zcut
    simp only [side,h']
  let X := (orbit H x).toFinset
  have left : (↑X : Set I)=orbit H x := Set.coe_toFinset _
  have right : (↑(Xᶜ) : Set I)=orbit H y := by rw [coe_compl,left,split_orbits H x y proper split]
  have extra (Y : Finset I) (j : I) (hY : (↑Y : Set I)=orbit H j) : hasExtra c Y := by
    have mem (i) : i∈Y ↔ i∈orbit H j := by change i∈(↑Y : Set I) ↔ _;rw [hY]
    exact pool_extra M reach c e einj Y ⟨j,(mem j).mpr (mem_orbit_self _)⟩
      (fun i hi => (mem _).mpr ((same [] (by simp) i j).mpr ((mem i).mp hi)))
      (fun a i hi => (mem _).mpr ((same [a] (by simp) i j).mpr ((mem i).mp hi)))
  exact rectangle_finish M hs u ul ur f c shape e entry A raw x y t tl
    ((endrow x).trans ((congrArg e hit).trans (endrow y).symm))
    X left right (extra X x left) (extra Xᶜ y right)

#print axioms canonical
end TenFirstThree
