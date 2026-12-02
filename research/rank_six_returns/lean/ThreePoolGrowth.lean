import WeightedBallGrowth

/-! Three properly nested colors would require three disjoint physical
pools, each larger than its representative set by the cheap return radius. -/
namespace ThreePoolGrowth
open Finset SixReturnMotion WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem no_chain {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (einj : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (l k : ℕ) (lk : l≤k) (n : Fintype.card Q<6+3*l)
    (bij : ∀ s : List α,s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s))) :
    ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) X →
      Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Y → False := by
  classical
  intro X Y xnon xy yp sx sy
  let row (s : List α) (i : I) := c (M.evalFrom (e i) s)
  have reflected (Z : Finset I) (st : Stable (action (generator M e c k)) (fun g => g.val∈generator M e c l) Z)
      (s : List α) (sl : s.length≤l) (i : I) : row s i∈Z ↔ i∈ Z := by
    let g := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (bij s (sl.trans lk)))
    have gk : g∈generator M e c k := ⟨s,sl.trans lk,fun _ => rfl⟩
    have gl : g∈generator M e c l := ⟨s,sl,fun _ => rfl⟩
    have into : Z.image (row s)⊆Z := image_subset_iff.mpr (fun j hj => st j hj ⟨g,gk⟩ gl)
    have eq : Z.image (row s)=Z := eq_of_subset_of_card_le into (by rw [card_image_of_injective _ (bij s (sl.trans lk))])
    constructor
    · intro h;rw [←eq] at h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (bij s (sl.trans lk) he) ▸ hj
    · exact fun z => into (mem_image_of_mem _ z)
  let pool (Z : Finset I) := univ.filter (fun q : Q => c q∈Z)
  have growPool (Z : Finset I) (ne : Z.Nonempty) (proper : Z≠univ)
      (pres : ∀ s : List α,s.length≤l → ∀ i∈Z,row s i∈Z) : Z.card+l≤(pool Z).card := by
    have s0 := bij [] (by simp)
    have onto := (Finite.injective_iff_bijective.mp s0).surjective
    obtain ⟨j,hj⟩ : ∃ j : I,j∉Z := by by_contra! h;exact proper (eq_univ_of_forall h)
    obtain ⟨i,hi⟩ := onto j
    have np : pool Z≠univ := by
      intro eq
      have hh : e i∈pool Z := eq ▸ mem_univ _
      exact hj (hi ▸ (mem_filter.mp hh).2)
    have h := short_ball M reach (Z.image e) (pool Z) (ne.image _) np l (by
      intro q hq s sl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,pres s sl i hi⟩)
    rwa [card_image_of_injective _ einj] at h
  have xsub : X⊆Y := xy.le
  have dx : (Y \ X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xsub).mp xy))
  have ynon : Yᶜ.Nonempty := by by_contra! hh;apply yp;simpa using congrArg (fun T : Finset I => Tᶜ) hh
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => xsub (eq ▸ mem_univ i)))
  have dp : Y \ X≠univ := by
    obtain ⟨i,hi⟩ := xnon
    intro eq;have h : i∈Y \ X := eq ▸ mem_univ _
    exact (mem_sdiff.mp h).2 hi
  have cp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := xnon
    intro eq;have h : i∈Yᶜ := eq ▸ mem_univ _
    exact (mem_compl.mp h) (xsub hi)
  have a1 := growPool X xnon xp (fun s sl i h => (reflected X sx s sl i).mpr h)
  have a2 := growPool (Y \ X) dx dp (by
    intro s sl i hi
    obtain ⟨ay,ax⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(reflected Y sy s sl i).mpr ay,fun h => ax ((reflected X sx s sl i).mp h)⟩)
  have a3 := growPool Yᶜ ynon cp (by
    intro s sl i hi; exact mem_compl.mpr (fun h => mem_compl.mp hi ((reflected Y sy s sl i).mp h)))
  have px : pool X ⊆ pool Y := by
    intro i h;exact mem_filter.mpr ⟨mem_univ _,xsub (mem_filter.mp h).2⟩
  have e1 : pool (Y\X)=pool Y\pool X := by ext q;simp [pool]
  have e2 : pool Yᶜ=(pool Y)ᶜ := by ext q;simp [pool]
  rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xsub] at a2
  rw [e2,card_compl,card_compl,Fintype.card_fin] at a3
  have h1 := card_le_card xsub
  have h2 := card_le_card px
  have h3 := Y.card_le_univ
  have h4 := (pool Y).card_le_univ
  simp only [card_univ,Fintype.card_fin] at h3 h4
  omega

#print axioms no_chain
end ThreePoolGrowth
