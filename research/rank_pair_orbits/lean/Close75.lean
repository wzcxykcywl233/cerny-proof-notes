import Switch75
import Close76

/-! The two-sided capacity estimate pays for ranks nine through
two in the small-depth cases. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
theorem price75 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (hi : Fintype.card Q≤75) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401) := by
  let B:=Fintype.card Q+(if Fintype.card Q≤73 then 5255 else 5401)
  have budget : (Fintype.card Q≤73 ∧ B=Fintype.card Q+5255) ∨ B=Fintype.card Q+5401 := by
    unfold B
    split <;> omega
  let n:=Fintype.card Q
  let d:=v.length
  let Goal:=∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B
  let P:=fun t : ℕ => PairIn M 10 (d+n-7-t)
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
  have enough (h : ℕ) (small : 33*d+73*n≤B+298+19*h) (hl : h≤d) (p : P h) : Goal := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases done : 33*d+73*n≤B+298
  · exact enough 0 (by omega) (by omega) base
  have bottom : 10≤d := by omega
  have close (t h m l H : ℕ) (p : P t) (fit : Fits n d B t h m l H) (q : ¬P h) : Goal :=
    pay M hs a size reach e c ei onto entry v depth bad earlier r10 B t h m l H fit p q
  have usePrice (t h m l H : ℕ) (p : P t) (small : 33*d+73*n≤B+298+19*h)
      (fit : Fits n d B t h m l H) : Goal := by
    by_cases q : P h
    · exact enough h small (by have := fit.2.1;omega) q
    exact close t h m l H p fit q
  by_cases first : d≤14
  · have plan : ∃ h l H : ℕ, 33*d+73*n≤B+298+19*h ∧ Fits n d B 0 h (d-1) l H := by
      interval_cases d
      · refine ⟨2,6,21,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨4,5,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨6,4,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨7,4,19,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · by_cases lowN : Fintype.card Q≤73
        · refine ⟨9,3,17,by omega,?_⟩
          unfold Fits
          refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
          exact ⟨by omega,by omega,by omega,by omega,by omega⟩
        refine ⟨9,3,18,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨h,l,H,small,fit⟩:=plan
    exact usePrice 0 h (d-1) l H base small fit
  by_cases four : P 4
  · by_cases e15 : d=15
    · apply usePrice 4 11 14 2 18 four (by omega)
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    by_cases e16 : d=16
    · apply usePrice 4 13 15 1 17 four (by omega)
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    by_cases e17 : d=17
    · apply usePrice 4 14 16 1 0 four (by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    by_cases cut : P (2*d-20)
    · obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ cut
      simp only [List.length_cons,List.length_append,List.length_nil] at wl
      exact ⟨w,hw,by omega⟩
    exact switchPrice75 M hs a size reach e c ei onto entry v depth bad earlier hi
      (by omega) four cut
  exact close 0 4 14 9 0 base
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩ four

theorem short75 : Short 75 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  obtain ⟨w,hw,wl⟩:=price75 M hs a lo reach e c ei onto entry v depth bad earlier r10 hi
  split at wl <;> exact ⟨w,hw,by norm_num;omega⟩

theorem elevenFrom75 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 75≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  lift57 75 (by decide) (by decide) short75 (fun D h b r t => elevenFrom76 D h b r t) M hs a rank ge

#print axioms price75
#print axioms short75
#print axioms elevenFrom75
end LongReturns.Window57
