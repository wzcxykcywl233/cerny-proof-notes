import Boundary88

/-! Keep the ten-point fee independent. A sufficient condition for the
next six depths, not a proof of the missing fee bound. -/
namespace LongReturns.Fee88
open Finset OddCycle ChromaticFive LowWord.Reuse SaturatedRows OrbitWindow Palette55
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu



set_option maxRecDepth 4096 in
theorem withTen (M : DFA α Q) (hs : M.IsSynchronizing)
    (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) (C : ℕ) (p10 : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+289≤47*b.length+12*u10.length+58*Fintype.card Q+24*C := by
  have graph:=Projected55.boundary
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


def Wanted : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) → Fintype.card Q=88 →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α, 21≤v.length → v.length≤26 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    PairIn M 10 ((2683-12*v.length)/24)

theorem pending (fee : Wanted) : Boundary88.Pending88 := by
  intro α Q inst dec M hs a rank reach size e c ei onto entry v lo hi bad earlier
  have p:=fee M hs a rank reach size e c ei onto entry v lo hi bad earlier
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
  obtain ⟨w,hw,wl⟩:=withTen M hs (by omega) [a] u ra low _ p
  simp only [u,List.length_append,List.length_cons,List.length_nil] at wl
  exact ⟨w,hw,by omega⟩

theorem from88 (fee : Wanted) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 88≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  Boundary88.elevenFrom88_of_pending (pending fee) M hs a rank ge

#print axioms withTen
#print axioms pending
#print axioms from88
end LongReturns.Fee88
