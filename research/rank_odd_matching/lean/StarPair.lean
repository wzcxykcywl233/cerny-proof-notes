import ThreePair

/-! A cheap pair with a fixed endpoint and one transitive complement.
A high-price blocked edge from the fixed endpoint spreads over all nine
remaining labels at the triple price.  These labels then form a clique. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem starPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (x y : I) (ne : x≠y)
    (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (nine : Cell M e c l ({x,y} : Finset I)ᶜ)
    (P : ℕ) (p3 : PairIn M 3 P) (cheap : Cheap M P (e x) (e y)) :
    PairIn M 2 (P+8*(l+1)+Fintype.card Q) := by
  let T:=P+8*(l+1)
  let U:=({x,y} : Finset I)ᶜ
  have pt : P≤T:=Nat.le_add_right _ _
  by_cases hit : ∃ z∈U, Blocked M e T x z
  · obtain ⟨z,hz,ed⟩:=hit
    have fixed (w : List (Letter α l)) : (action M e c l).evalFrom x w=x := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w g ih =>
        rw [DFA.evalFrom_of_append,ih]
        exact fx g.val g.property
    have all (i : I) (hi : i∈U) : Blocked M e P x i := by
      obtain ⟨v,vh⟩:=nine.2.2.2 z hz i hi
      obtain ⟨w,out,wl⟩:=FiveWindow.short_exit (action M e c l) z (U.erase i)
        ⟨v,by rw [vh];exact notMem_erase _ _⟩
      rw [card_erase_of_mem hi,show U.card=9 by rw [show U=({x,y} : Finset I)ᶜ from rfl,
        card_compl,Fintype.card_fin,card_pair ne]] at wl
      have win : (action M e c l).evalFrom z w=i := by
        by_contra no
        exact out (mem_erase.mpr ⟨no,cellWord nine z hz w⟩)
      have hard:=pushHard entry (show P+8*(l+1)≤T from le_rfl) wl ed
      rw [win,fixed] at hard
      exact hard
    apply relax (finishCut M hs reach a e c onto entry P {x,y} _ _)
      (Nat.add_le_add_right pt _)
    · intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact Cheap.refl _ _ _
      · exact cheap
      · exact cheap.symm
      · exact Cheap.refl _ _ _
    intro i hi j hj
    have paint:=OddCycle.pull M e _ _ (OddCycle.fourPaint M P p3)
    have small : ({x,i,j} : Finset I).card≤4 := by
      have h:=card_insert_le x ({i,j} : Finset I)
      have g:=card_insert_le i ({j} : Finset I)
      rw [card_singleton] at g
      omega
    obtain ⟨col,ok⟩:=paint _ small
    have xi : col x≠col i:=fun eq => all i (mem_compl.mpr hi)
      (ok x (by simp) i (by simp) eq)
    have xj : col x≠col j:=fun eq => all j (mem_compl.mpr hj)
      (ok x (by simp) j (by simp) eq)
    exact ok i (by simp) j (by simp) (by omega)
  have single (z : I) : Cheap M T (e x) (e z) := by
    by_cases member : z∈({x,y} : Finset I)
    · simp only [mem_insert,mem_singleton] at member
      rcases member with rfl|rfl
      · exact Cheap.refl _ _ _
      · exact inc cheap pt
    by_contra no
    exact hit ⟨z,mem_compl.mpr member,no⟩
  apply pairSign M hs reach a e c onto entry T {x} (singleton_nonempty x) {x} (by rfl)
  · intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact Cheap.refl _ _ _
  · intro i hi
    exact ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1).elim
  intro i hi j _
  rw [mem_singleton.mp hi]
  exact single j

#print axioms starPair
end LongReturns.Window55
