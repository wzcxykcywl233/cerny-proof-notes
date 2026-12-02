import SinglePointPool
import DoublePointPool
import DefectRow

/-! Physical-word accounting at a two-block first singular return. -/
namespace BoundaryOutput
open Finset PoolRows DefectRow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {I : Type*} [Fintype I] [DecidableEq I]

def Result {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (L r A F Z : ℕ) : Prop :=
  (∃ w : List α,(univ.image (fun q => M.evalFrom q w)).card+2≤r ∧ w.length≤L+2*F+2*A) ∨
  (∃ w : List α,M.IsSynchronizingWord w ∧
    (w.length≤L+F+RouteIteration.bank (SinglePointPool.price (r-1) A Z F) (r-1) ∨
     w.length≤L+F+RouteIteration.bank (DoublePointPool.price (r-2) A F) (r-1)))

theorem enter {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (f : I → I) (F : ℕ) (fr : Row M e f F) : ∃ w : List α,
    (univ.image (fun q => M.evalFrom q w)).card≤(univ.image f).card ∧ w.length≤t.length+F := by
  classical
  obtain ⟨u,ul,act⟩ := fr
  have sub : univ.image (fun q => M.evalFrom q (t++u))⊆(univ.image f).image e := by
    intro q hq;obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨f (c x),mem_image_of_mem _ (mem_univ _),?_⟩
    rw [DFA.evalFrom_of_append,entry,act]
  exact ⟨t++u,(card_le_card sub).trans card_image_le,by simp;omega⟩

theorem quick {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s g : I → I) (S : Witness s) (G : Witness g) (A F Z : ℕ) (sr : Row M e s F) (gr : Row M e g F)
    (p : Equiv.Perm I) (pr : Row M e p (2*A)) (out : p S.missed∉G.ker) :
    Result M t.length (Fintype.card I) A F Z := by
  have drop := avoid s g S G p out
  obtain ⟨w,rank,wl⟩ := enter M e c t entry (g ∘ p ∘ s) _ (comp (comp sr pr) gr)
  exact Or.inl ⟨w,by omega,by omega⟩

theorem done {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s g : I → I) (F B : ℕ) (sr : Row M e s F) (gr : Row M e g B) (X : Finset I)
    (inside : univ.image s⊆X) (one : (X.image g).card≤1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤t.length+F+B := by
  obtain ⟨w,rank,wl⟩ := enter M e c t entry (g ∘ s) _ (comp sr gr)
  have use : univ.image (g ∘ s)⊆X.image g := by rw [←image_image];exact image_subset_image inside
  exact ⟨w,sync_of_one M (rank.trans ((card_le_card use).trans one)),by omega⟩

#print axioms quick
#print axioms done
end BoundaryOutput
