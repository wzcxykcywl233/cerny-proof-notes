import LongRoute
import NewFrontier

/-! A single chain of actual prefixes, with simultaneous time guarantees
for every loss from three to floor(r/2)+1. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem milestones (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (r : ℕ) (lo : 6≤r) (rank : (univ.image (fun q => M.step q a)).card=r) :
    ∃ f : ℕ→List α,
      (∀ i : ℕ,3≤ i → i≤r/2 → ∃ u : List α,f (i+1)=f i++u) ∧
      (∀ j : ℕ,3≤j → j≤r/2+1 →
        (univ.image (fun q => M.evalFrom q (f j))).card≤r-j ∧
        6*(f j).length+3*j*(Fintype.card Q-r)+6≤total (Fintype.card Q-r) j) := by
  obtain ⟨z,B,small,zl,p,b⟩:=startThree M hs reach a r lo rank
  suffices chain : ∀ h : ℕ,3≤h → h≤r/2+1 → ∃ f : ℕ→List α,
      (∀ i : ℕ,3≤ i → i<h → ∃ u : List α,f (i+1)=f i++u) ∧
      (∀ j : ℕ,3≤j → j≤h →
        (univ.image (fun q => M.evalFrom q (f j))).card≤r-j ∧
        6*(f j).length+3*j*(Fintype.card Q-r)+6≤total (Fintype.card Q-r) j) by
    obtain ⟨f,hf,good⟩:=chain (r/2+1) (by omega) le_rfl
    exact ⟨f,fun i il ii => hf i il (by omega),good⟩
  intro h h3 hh
  induction h,h3 using Nat.le_induction with
  | base =>
    refine ⟨fun _ => z,fun i il iu => by omega,?_⟩
    intro j jl ju
    rw [show j=3 by omega]
    apply And.intro small
    change 6*z.length+3*3*(Fintype.card Q-r)+6≤total (Fintype.card Q-r) 3
    unfold total
    omega
  | succ h h3 ih =>
    obtain ⟨f,hf,good⟩:=ih (by omega)
    obtain ⟨sub,bl⟩:=good h h3 le_rfl
    obtain ⟨C,pc,cl⟩:=pricedFromThree M hs a r rank B p b h h3 (by omega) (by omega)
    obtain ⟨w,wl,ws⟩:=ChromaticFive.drop M _ _ pc _ sub
    let g (i : ℕ) := if i≤h then f i else f h++w
    refine ⟨g,?_,?_⟩
    · intro i il iu
      by_cases eq : i=h
      · subst i
        exact ⟨w,by simp [g]⟩
      simpa only [g,if_pos (show i+1≤h by omega),if_pos (show i≤h by omega)] using hf i il (by omega)
    · intro j jl ju
      by_cases lt : j≤h
      · simpa only [g,if_pos lt] using good j jl lt
      rw [show j=h+1 by omega,show g (h+1)=f h++w by simp [g]]
      constructor
      · simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append,Nat.sub_sub] using ws
      · have recu (N : ℕ) : total N (h+1)=total N h+3*tariff N h := by
          unfold total tariff
          obtain ⟨i,eq⟩:=Nat.exists_eq_add_of_le h3
          rw [eq,show 3+i-1=i+2 by omega,show 2*(3+i)-1=2*i+5 by omega,
            show 3+i+1-1=i+3 by omega,show 2*(3+i+1)-1=2*i+7 by omega]
          ring
        rw [List.length_append,recu,
          show 3*(h+1)*(Fintype.card Q-r)=3*h*(Fintype.card Q-r)+3*(Fintype.card Q-r) by ring]
        omega

#print axioms milestones
#print axioms RankSevenFromTwentyOne.square
#print axioms eightSquare
#print axioms nineSquare
#print axioms tenSquare
#print axioms LongReturns.NewFrontier.reduce
end LongReturns.OrbitWindow
