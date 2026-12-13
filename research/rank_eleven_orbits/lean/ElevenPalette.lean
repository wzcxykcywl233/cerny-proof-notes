import Palette
import AffinePrices

/-! A purely graph-theoretic premise, independent of the automaton.
The proof of this premise via odd-girth homomorphisms is in the notes. -/
namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive TightOdd LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Cover (g r : ℕ) : Prop :=
  ∀ {I : Type} [DecidableEq I] (R : I→I→Prop), (∀ x y,R x y → R y x) →
    ∀ U : Finset I, U.card≤r →
    (∀ Z : Finset I, Z.card<g → Bicolour R Z) →
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j

def Boundary : Prop := Cover 7 11 ∧ Cover 9 11

theorem step (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g r : ℕ) (large : 3≤g) (odd : g%2=1)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤r) (graph : Cover g r)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  let R (x y : Q):= ¬Cheap M B x y
  have small (Z : Finset Q) (h : Z.card<g) : Bicolour R Z := by
    obtain ⟨col,ok⟩:=paint Z (by omega)
    exact ⟨col,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  obtain ⟨key,ok⟩:=graph R (fun _ _ h p => h p.symm) _ size small
  exact paletteStep M hs u g large odd B paint key ok

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu



set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (graph : Boundary) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+505≤47*b.length+36*u10.length+82*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have eight:=step M hs b 7 11 (by decide) (by decide) rank graph.1 _
    (sixPaint M _ _ p3 p5)
  have small:=step M hs b 9 11 (by decide) (by decide) rank graph.2 _ eight
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) r10 small
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms step
#print axioms elevenTwo
end LongReturns.Palette55
