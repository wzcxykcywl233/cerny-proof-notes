import ProperTerminal

/-! A proper terminal component of a ten-state table with a rank-at-most-five
letter can be reached and reset within 81 original letters. -/
namespace TenProperRankFive
open Finset CernyTerminalSplice CernyTerminalBudgets
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem bounded_five_nine {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 5)
    (low : 5 ≤ Fintype.card Q) (high : Fintype.card Q ≤ 9) :
    ∃ s, M.IsSynchronizingWord s ∧ s.length ≤ 80 := by
  have entry : ∃ u : List α, (univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      u.length ≤ Fintype.card Q - 2 := by
    change (univ.image (fun q => M.evalFrom q [a])).card ≤ 5 at ha
    by_cases h : (univ.image (fun q => M.evalFrom q [a])).card ≤ 4
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u,h1,h2⟩ := pin_image_compression M hs [a] (by omega)
    exact ⟨u,by omega,by simp only [List.length_singleton] at h2; omega⟩
  obtain ⟨u,hu,hl⟩ := entry
  obtain ⟨s,hs,hb⟩ := short_rank_four_reset M hs low a ha u hu
  refine ⟨s,hs,?_⟩
  generalize he : Fintype.card Q = m at low high hl hb
  interval_cases m <;> norm_num [Nat.choose] at hb <;> omega

/-- For a letter of rank ≤4, the rough bound leaves enough to deliver up
to five physical survivors, even from an ambient ten-state table. -/
theorem bounded_four_nine {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 4)
    (low : 5 ≤ Fintype.card Q) (high : Fintype.card Q ≤ 9) :
    ∃ s, M.IsSynchronizingWord s ∧ 1 + 5*(10-Fintype.card Q) + s.length ≤ 81 := by
  obtain ⟨s,hw,hlen⟩ := short_rank_four_reset M hs low a (by omega) [a] (by exact ha)
  refine ⟨s,hw,?_⟩
  simp only [List.length_singleton] at hlen
  generalize he : Fintype.card Q = m at low high hlen ⊢
  interval_cases m <;> norm_num [Nat.choose] at hlen ⊢ <;> omega

theorem proper_terminal_ten {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card ≤ 5)
    (n : Fintype.card Q=10)
    (D : Finset Q) (d : D) (closed : ∀ x ∈ D, ∀ z, M.step x z ∈ D)
    (proper : D.card < Fintype.card Q) (syncD : (restricted M D d closed).IsSynchronizing)
    : ∃ w, M.IsSynchronizingWord w ∧ w.length ≤ 81 := by
  classical
  let R := restricted M D d closed
  let T := univ.image (fun q => M.step q a)
  let U := univ.image (fun b : D => R.step b a)
  let V := U.image Subtype.val
  have vv : V.card=U.card := card_image_of_injective _ Subtype.val_injective
  have vin : V ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have rankD : U.card ≤5 := by
    change T.card ≤5 at ha
    have := card_le_card vin
    omega
  by_cases eq5 : U.card=5
  · have full : V=T := Finset.eq_of_subset_of_card_le vin (by change T.card≤5 at ha; rw [vv,eq5]; exact ha)
    have entr (x : Q) : M.step x a ∈ D := by
      have h : M.step x a ∈ T := mem_image.mpr ⟨x,mem_univ _,rfl⟩
      rw [←full] at h
      obtain ⟨y,_,he⟩ := mem_image.mp h
      exact he ▸ y.property
    have md : Fintype.card D = D.card := Fintype.card_coe _
    have lt := card_le_univ U
    have get := bounded_five_nine R syncD a rankD (by omega) (by omega)
    obtain ⟨s,⟨z,hz⟩,hsz⟩ := get
    refine ⟨[a]++s,⟨z.val,fun x => ?_⟩,?_⟩
    · change M.evalFrom (M.step x a) s = z.val
      simpa [R,restricted_eval] using congrArg Subtype.val (hz ⟨_,entr x⟩)
    · simp only [List.length_append,List.length_singleton]
      omega
  · have md : Fintype.card D = D.card := Fintype.card_coe _
    have get : ∃ s, R.IsSynchronizingWord s ∧ 1+5*(10-D.card)+s.length ≤ 81 := by
      by_cases low : 5 ≤ Fintype.card D
      · obtain ⟨s,hw,h⟩ := bounded_four_nine R syncD a (by change U.card≤4; omega) low (by omega)
        exact ⟨s,hw,by omega⟩
      · obtain ⟨s,hw,h⟩ := small_power R syncD
        have h16 : 2^(Fintype.card D)≤16 := by
          apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show Fintype.card D≤4 by omega))
          decide
        exact ⟨s,hw,by omega⟩
    obtain ⟨s,hw,h⟩ := get
    obtain ⟨v,_,_,hres,hlen⟩ := splice_restricted M D d closed hs [a] 5 ha s hw
    refine ⟨[a]++v++s,hres,?_⟩
    simp only [List.length_singleton] at hlen
    apply hlen.trans
    rw [n];omega

#print axioms proper_terminal_ten
end TenProperRankFive
