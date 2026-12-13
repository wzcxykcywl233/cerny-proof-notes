import Degree
import NoTwins
import SelectNine
import EdgePrice

/-! Project onto at most 2k+1 labels and remove the exceptional
regular graph using a second, independent projection onto at most 2k+3. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem exceptional (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset Q) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset Q,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) : Shape R (2*k+1) 3 U := by
  obtain ⟨uc,deg⟩:=regular R sym refl k lo U pos small cap avoid
  exact ⟨uc,deg,noTwins R sym refl k lo U uc cap avoid deg⟩

theorem twoWords (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 2≤k) (ge : 2*k+3≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+3)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  obtain ⟨w,wl,small,good⟩:=selectShape M hs (2*k+1) 3 (by omega) (by omega) ge
    u b ru rb R sym refl
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) :=
    fun avoid => good (exceptional R sym refl k lo _ pos small
      (fun X _ => upper M k B price X) avoid)
  exact SplitWindow.relax (testEdge M hs k B lo w hit) (by omega)

#print axioms exceptional
#print axioms twoWords
end LongReturns.Seven56
