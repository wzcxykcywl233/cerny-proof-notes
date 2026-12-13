import Fee88
import ExtraEleven

/-! Directly solve Pending88 without the uniform ten-point hypothesis. -/
namespace LongReturns.Seven56
open Finset SaturatedRows OrbitWindow
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem depth88 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=11) (size : Fintype.card Q=88)
    (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤6126+33*v.length := by
  let u:=a::(v++[a])
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤11:=by
    change (univ.image (fun q => M.step q a)).card≤11
    exact rank.le
  have low : (univ.image (fun q => M.evalFrom q u)).card≤10 := by
    let X:=univ.image (ret M e c v)
    have xc : X.card≤10:=by
      have b:=X.card_le_univ
      by_contra! fail
      have eq : X.card=(univ : Finset (Fin 11)).card:=by simp at b ⊢; omega
      exact bad (by simpa [Set.injOn_univ] using
        (card_image_iff.mp eq : Set.InjOn (ret M e c v) (univ : Finset (Fin 11))))
    have sub : univ.image (fun q => M.evalFrom q u) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩:=mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show u=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans xc)
  obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs (by omega) [a] u ra low
  simp only [u,List.length_append,List.length_cons,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

theorem pending88 : Boundary88.Pending88 := by
  intro α Q inst dec M hs a rank _ size e c _ _ entry v _ hi bad _
  obtain ⟨w,hw,wl⟩:=depth88 M hs a rank size e c entry v bad
  have paid : w.length≤6984 := by omega
  exact ⟨w,hw,by omega⟩

theorem elevenFrom88 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 88≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  Boundary88.elevenFrom88_of_pending pending88 M hs a rank ge

#print axioms depth88
#print axioms pending88
#print axioms elevenFrom88
end LongReturns.Seven56
