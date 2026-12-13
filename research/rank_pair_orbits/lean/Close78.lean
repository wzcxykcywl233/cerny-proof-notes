import ClosedPrice

/-! Resolve the condition in Narrow78. An expensive ten-set itself
produces the invariant pair. No restriction on the nine-word search
or the first radius of another collision is required. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56
open SplitWindow (inc relax Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem fixedPrice (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bot : 1≤v.length) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (l L : ℕ) (lk : l≤v.length-1)
    (small : Fintype.card Q<11+4*(v.length-1)+l)
    (budget : Fintype.card Q≤L+l+9) (room : 2*v.length≤L+1)
    (fx : ∀ w : List α,w.length≤l → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+265≤40*v.length+65*Fintype.card Q := by
  let k:=v.length-1
  have perm (u : List α) (h : u.length≤k) := earlier u (by omega)
  have st:=Row56.keepPair M reach a e c onto entry (by decide) v x y ne hit k l (L-v.length) L
    lk (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fx
    (by rw [Fintype.card_fin];exact fail)
  exact closedPrice M hs a size reach e c ei onto entry v bot depth bad earlier x y ne hit 0 (by decide) (.inl rfl) k (by omega) (by omega) (.inr ⟨st,
    (pairCells M reach e c ei onto l k lk small perm x y ne (fun w wl => (fx w wl).1) st)⟩) |>.imp
    (fun _ ⟨hw,wl⟩ => ⟨hw,by omega⟩)

theorem thin : Boundary78.Thin := by
  intro α Q inst dec M hs a _ size reach e c ei onto entry v lo hi bad earlier _
  dsimp only
  intro fail _ _ _ x y ne hit fixed _ _
  let d:=v.length
  let L:=if d=17 then 66 else if d=18 then 64 else 63
  have table : (d=17 ∧ L=66) ∨ (d=18 ∧ L=64) ∨ (d=19 ∧ L=63) := by
    unfold L
    split
    · omega
    split <;> omega
  have fx (w : List α) (wl : w.length≤12) :=
    fixed w (show w.length≤L-(69-d)-1 by omega)
  obtain ⟨w,hw,wl⟩:=fixedPrice M hs a (by omega) reach e c ei onto entry v (by omega)
    (by omega) bad earlier x y ne hit 12 L (by omega) (by omega)
    (by omega) (by omega) fx fail
  exact ⟨w,hw,by omega⟩

theorem elevenFrom78 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  Boundary78.fromThin thin M hs a rank ge

#print axioms fixedPrice
#print axioms thin
#print axioms elevenFrom78
end LongReturns.Window57
