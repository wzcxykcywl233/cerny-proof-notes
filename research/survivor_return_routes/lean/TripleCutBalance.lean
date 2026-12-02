import PoolBalls

/-! Three invariant cells at radius five in a 22-state table force a
large physical fiber for every point fixed up to radius two. -/
namespace TripleCutBalance
open Finset PoolBalls SixReturnMotion WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

def Fixed {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (i : I) :=
  ∀ w : List α,w.length≤2 → row M e c w i=i

theorem fixed_large {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (n : Fintype.card Q=22) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (einj : Function.Injective e)
    (perm : ∀ s : List α,s.length≤9 → Function.Injective (row M e c s))
    (X Y : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yp : Y≠univ)
    (ix : Invar M e c 5 X) (iy : Invar M e c 5 Y) (i : I) (fix : Fixed M e c i) :
    6≤(pool c {i}).card := by
  classical
  have onto : Function.Surjective c := by
    intro j
    obtain ⟨t,ht⟩ := (Finite.injective_iff_bijective.mp (perm [] (by simp))).surjective j
    exact ⟨e t,ht⟩
  have si : Invar M e c 2 {i} := by
    intro w wl j
    simp only [mem_singleton]
    rw [←fix w wl] at ⊢
    exact ⟨fun h => by rw [(perm w (by omega)) h,fix w wl], fun h => by rw [fix w wl] at h;rw [h]⟩
  have xs : X⊆Y := xy.le
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset xs).mp xy))
  have cn : Yᶜ.Nonempty := by by_contra! hh;apply yp;simpa using congrArg (fun T : Finset I => Tᶜ) hh
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun j => xs (eq ▸ mem_univ j)))
  have dp : Y\X≠univ := by
    obtain ⟨j,hj⟩ := xn
    intro eq;have h : j∈Y\X := eq ▸ mem_univ _
    exact (mem_sdiff.mp h).2 hj
  have cp : Yᶜ≠univ := by
    obtain ⟨j,hj⟩ := xn
    intro eq;have h : j∈Yᶜ := eq ▸ mem_univ _
    exact (mem_compl.mp h) (xs hj)
  have idif : Invar M e c 5 (Y\X) := by intro w wl j;simp only [mem_sdiff,ix w wl j,iy w wl j]
  have icom : Invar M e c 5 Yᶜ := by intro w wl j;simp only [mem_compl,iy w wl j]
  have a1 := grow M reach e c einj onto X xn xp 5 ix
  have a2 := grow M reach e c einj onto (Y\X) dn dp 5 idif
  have a3 := grow M reach e c einj onto Yᶜ cn cp 5 icom
  have px : pool c X ⊆ pool c Y := by
    intro q h;exact mem_filter.mpr ⟨mem_univ _,xs (mem_filter.mp h).2⟩
  have e1 : pool c (Y\X)=pool c Y\pool c X := by ext q;simp [pool]
  have e2 : pool c Yᶜ=(pool c Y)ᶜ := by ext q;simp [pool]
  have cells (O : Finset I) (proper : O≠univ) (inv : Invar M e c 5 O) (hi : i∈O)
      (cap : (pool c O).card≤O.card+6) : 6≤(pool c {i}).card := by
    have inc : {i}⊆O := singleton_subset_iff.mpr hi
    by_cases eq : {i}=O
    · have h := grow M reach e c einj onto {i} (singleton_nonempty _) (eq.symm ▸ proper) 5 (eq.symm ▸ inv)
      simpa using h
    · exact (no_split M reach e c einj onto O {i} (singleton_nonempty _) (ssubset_of_subset_of_ne inc eq)
        proper inv si cap).elim
  rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xs] at a2
  rw [e2,card_compl,card_compl,Fintype.card_fin,n] at a3
  have h1 := card_le_card xs
  have h2 := card_le_card px
  have h3 := Y.card_le_univ
  have h4 := (pool c Y).card_le_univ
  simp only [card_univ,Fintype.card_fin,n] at h3 h4
  by_cases hi : i∈X
  · exact cells X xp ix hi (by omega)
  by_cases hy : i∈Y
  · apply cells (Y\X) dp idif (mem_sdiff.mpr ⟨hy,hi⟩)
    rw [e1,card_sdiff_of_subset px,card_sdiff_of_subset xs];omega
  · apply cells Yᶜ cp icom (mem_compl.mpr hy)
    rw [e2,card_compl,card_compl,Fintype.card_fin,n];omega

#print axioms fixed_large
end TripleCutBalance
