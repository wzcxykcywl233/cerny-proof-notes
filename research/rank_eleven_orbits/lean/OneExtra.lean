import Palette
import SharedPalette
import AffinePrices

/-! Unconditional palette escape, at any odd g with at most g+1 labels. -/
namespace LongReturns.TightOdd
open Finset OddCycle ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem oneExtra (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g : ℕ) (large : 5≤g) (odd : g%2=1)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤g+1)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  let R (x y : Q):= ¬Cheap M B x y
  have small (Z : Finset Q) (h : Z.card<g) : Bicolour R Z := by
    obtain ⟨col,ok⟩:=paint Z (by omega)
    exact ⟨col,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  obtain ⟨key,ok⟩:=sharedPalette R (fun _ _ h p => h p.symm) _ g large size small
  exact paletteStep M hs u g (by omega) odd B paint key ok

theorem oneExtraPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (h : ℕ) (large : 1≤h) (ge : 2*h+4≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+4)
    (B : ℕ→ℕ) (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B h+2*u.length+2*Fintype.card Q-(2*h+3)) := by
  have paint:=paintOdd M B h price
  have step:=oneExtra M hs u (2*h+3) (by omega) (by omega) size _ paint
  exact SplitWindow.relax (AffinePrices.payRank M hs u _ _ ge size step) (by omega)

#print axioms oneExtra
#print axioms oneExtraPair
end LongReturns.TightOdd
