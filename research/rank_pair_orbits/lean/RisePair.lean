import FirstMove

/-! A swap of the two possible holes supplies tests from both
orientations and prolongs pair invariance. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem risePairAt (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3 ≤ Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (j m k L : ℕ) (jm : j ≤ m) (mk : m ≤ k) (hl : j+m+1 ≤ L)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c j {x,y})
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    (∀ u : List α,u.length ≤ j → ret M e c u x=x) ∨ Invar M e c m {x,y} := by
  by_cases fx : ∀ u : List α,u.length ≤ j → ret M e c u x=x
  · exact Or.inl fx
  right
  push Not at fx
  obtain ⟨w,wl,move⟩:=fx
  have wi:=perm w (wl.trans (jm.trans mk))
  have right : ret M e c w x=y := by
    have h:=(st w wl x).mpr (mem_insert_self _ _)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
  have left : ret M e c w y=x := by
    have h:=(st w wl y).mpr (by simp)
    exact (mem_insert.mp h).resolve_right (fun t => xy (wi (right.trans (mem_singleton.mp t).symm)))
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have swap (i : I) : (univ.erase i).image (ret M e c w)=univ.erase (ret M e c w i) := by
      rw [image_erase wi,image_univ_of_surjective (Finite.surjective_of_injective wi)]
    rcases omits xy _ hit X xc inj with init|init
    · rcases mem_insert.mp hz with h|h
      · exact Or.inl (by rw [h,init])
      exact Or.inr (by rw [mem_singleton.mp h,init,swap,right])
    rcases mem_insert.mp hz with h|h
    · exact Or.inr (by rw [h,init,swap,left])
    exact Or.inl (by rw [mem_singleton.mp h,init])
  apply OrbitWindow.reflect M e c m m le_rfl (fun _ ul => perm _ (ul.trans mk))
  intro z hz g gl
  let u:=g.val
  have ul : u.length ≤ m:=gl
  have ui:=perm u (ul.trans mk)
  have ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I) := by
    rcases both z hz with init|dest
    · rw [←init]
      exact (avoid u (by omega)).2
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  change ret M e c u z∈({x,y}:Finset I)
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

theorem risePair (M : DFA α Q) (a : α) (e : Fin 11→Q) (c : Q→Fin 11)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : Fin 11) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (kk : 16 ≤ k) (hl : 30 ≤ L)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c 13 {x,y})
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (∀ u : List α,u.length ≤ 13 → ret M e c u x=x) ∨ Invar M e c 16 {x,y} := by
  exact risePairAt M a e c entry (by rw [Fintype.card_fin];decide)
    v x y xy hit 13 16 k L (by decide) kk hl perm st (by rw [Fintype.card_fin];exact fail)

#print axioms risePairAt
#print axioms risePair
end LongReturns.Row56
