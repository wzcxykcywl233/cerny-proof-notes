import Pay57
import Lift57
import Close78

/-! Use the price at saving four a second time in the late part of
the short-return interval. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
theorem shortPrice (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (B : ℕ) (room : (Fintype.card Q≤76 ∧ Fintype.card Q+5549≤B) ∨
      (Fintype.card Q=77 ∧ 5776≤B)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤B := by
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
  have bottom : 12≤d := by omega
  have close (t h m l H : ℕ) (p : P t) (fit : Fits n d B t h m l H) (q : ¬P h) : Goal :=
    pay M hs a size reach e c ei onto entry v depth bad earlier r10 B t h m l H fit p q
  have usePrice (t h m l H : ℕ) (p : P t) (small : 33*d+73*n≤B+298+19*h)
      (fit : Fits n d B t h m l H) : Goal := by
    by_cases q : P h
    · exact enough h small (by have := fit.2.1;omega) q
    exact close t h m l H p fit q
  by_cases first : d≤16
  · have plan : ∃ h l H : ℕ, 33*d+73*n≤B+298+19*h ∧ Fits n d B 0 h (d-1) l H := by
      interval_cases d
      · refine ⟨2,8,25,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨3,8,23,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨5,7,22,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨7,6,20,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      · refine ⟨9,5,18,by omega,?_⟩
        unfold Fits
        refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ?_⟩
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨h,l,H,small,fit⟩:=plan
    exact usePrice 0 h (d-1) l H base small fit
  by_cases four : P 4
  · by_cases edge : d=17
    · apply usePrice 4 12 16 3 0 four (by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    apply usePrice 4 (d-3) 17 1 0 four (by omega)
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  exact close 0 4 14 11 0 base
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩ four

theorem short77 : Short 77 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  obtain ⟨w,hw,wl⟩:=shortPrice M hs a lo reach e c ei onto entry v depth bad earlier r10
    (5776-(77-Fintype.card Q)) (by omega)
  exact ⟨w,hw,by norm_num;omega⟩

theorem elevenFrom77 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 77≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  lift57 77 (by decide) (by decide) short77 (fun D h b r t => elevenFrom78 D h b r t) M hs a rank ge

theorem short76 : Short 76 := by
  intro α Q inst dec M hs a lo hi reach e c ei onto entry v bad earlier r10 depth
  obtain ⟨w,hw,wl⟩:=shortPrice M hs a lo reach e c ei onto entry v depth bad earlier r10
    (5625-(76-Fintype.card Q)) (by omega)
  exact ⟨w,hw,by norm_num;omega⟩

theorem elevenFrom76 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 76≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  lift57 76 (by decide) (by decide) short76 (fun D h b r t => elevenFrom77 D h b r t) M hs a rank ge

#print axioms shortPrice
#print axioms short77
#print axioms elevenFrom77
#print axioms short76
#print axioms elevenFrom76
end LongReturns.Window57
