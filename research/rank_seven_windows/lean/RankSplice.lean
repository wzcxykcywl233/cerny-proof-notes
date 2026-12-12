import WindowClosure

/-! A full-rank terminal image takes one step to enter. For smaller
images pay the ordinary entrance cost, then a lower-rank bound. -/
namespace LongReturns.RankSplice
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem assemble {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r n : ℕ) (size : Fintype.card Q=n)
    (rank : (univ.image (fun x => M.step x a)).card≤r) (f B : ℕ → ℕ) (C : ℕ)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=r →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → r≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤f (Fintype.card I))
    (small : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card≤r-1 → r-1≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤B (Fintype.card I))
    (top : f n≤C) (topB : B n≤C)
    (middle : ∀ m,m<n → r ≤ m → f m+1≤C)
    (lower : ∀ m,m<n → r-1 ≤ m → B m+1+r*(n-m)≤C)
    (tiny : 2^(r-2)+1+r*n≤C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤C := by
  classical
  have short {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I) (syncD : D.IsSynchronizing)
      (lt : Fintype.card I<r-1) :
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤2^(r-2) := by
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power D syncD
    exact ⟨w,hw,b.trans (Nat.pow_le_pow_right (by decide) (show Fintype.card I≤r-2 by omega))⟩
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases all : (univ.image (fun x => M.step x a)).card=r
    · obtain ⟨w,hw,wl⟩ := hard M hs all connected
        (all ▸ (univ.image (fun x => M.step x a)).card_le_univ)
      rw [size] at wl
      exact ⟨w,hw,wl.trans top⟩
    by_cases big : r-1≤Fintype.card Q
    · obtain ⟨w,hw,wl⟩ := small M hs (by omega) big
      rw [size] at wl
      exact ⟨w,hw,wl.trans topB⟩
    obtain ⟨w,hw,wl⟩ := short M hs (by omega)
    exact ⟨w,hw,by omega⟩
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply connected
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun x => M.step x a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤r := count ▸ (card_le_card sub).trans rank
  have cardD : Fintype.card D=D.card := Fintype.card_coe _
  by_cases all : U.card=r
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [count,all];exact rank)
    have enter (x : Q) : M.step x a∈D := by
      have mem : M.step x a∈F := mem_image_of_mem _ (mem_univ x)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have ge : r≤Fintype.card D := all ▸ U.card_le_univ
    obtain ⟨w,⟨y,hy⟩,b⟩ := hard R syncD all reachD ge
    have upper := middle _ (by omega) ge
    refine ⟨a::w,⟨y.val,fun x => ?_⟩,by rw [List.length_cons];omega⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step x a,enter x⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧
      1+r*(Fintype.card Q-D.card)+w.length≤C := by
    by_cases ge : r-1≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := small R syncD (by change U.card≤r-1;omega) ge
      have upper := lower _ (by omega) ge
      rw [cardD] at upper b
      exact ⟨w,hw,by rw [size];omega⟩
    obtain ⟨w,hw,b⟩ := short R syncD (by omega)
    have cost := Nat.mul_le_mul_left r (Nat.sub_le n D.card)
    exact ⟨w,hw,by rw [size];omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] r rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

#print axioms assemble
end LongReturns.RankSplice
