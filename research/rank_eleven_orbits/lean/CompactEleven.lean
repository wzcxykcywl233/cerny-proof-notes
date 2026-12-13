import ThreePair
import LastEleven
import MintEleven

/-! Preserve the price of the last pair as a parameter through the whole route. -/
namespace LongReturns.Window55
open SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (relax inc)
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
set_option maxHeartbeats 2200000 in
theorem compactEleven (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (J : ℕ)
    (third : ¬Trans M e c (v.length-1) → ¬Two M e c (v.length-1) (v.length-1) →
      ∀ B C : ℕ, PairIn M 3 B → PairIn M 5 C → PairIn M 7 (v.length+4*Fintype.card Q-22) →
      PairIn M 2 (B+C+J+Fintype.card Q)) (pos : 1≤v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+J := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  have lo : k<v.length:=by omega
  let u10:=a::(v++[a])
  have l10 : u10.length=d+2 := by simp [u10,d]
  have r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10 := by
    let X := univ.image (ret M e c v)
    have low : X.card≤10 := by
      have up := X.card_le_univ
      by_contra! fail
      have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
        change X.card=_
        rw [card_univ,Fintype.card_fin]
        rw [Fintype.card_fin] at up
        omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q u10) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show u10=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p10 : PairIn M 10 (d+n-7) :=
    relax (start M hs u10 10 (by decide) (by omega) r10) (by omega)
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14) :=
    relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19) :=
    relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22) :=
    relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23) :=
    relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22) :=
    relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (5*d+10*n-42) :=
    relax (reuse M hs u8 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r8 _ p5) (by omega)
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (10*d+21*n-103) :=
    relax (reuse M hs u6 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r6 _ p4) (by omega)
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)
  have p2 : PairIn M 2 ((10*d+21*n-103)+(2*d+6*n-22)+J+n) := by
    by_cases tr : Trans M e c k
    · exact relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
    by_cases chain : Two M e c k k
    · exact relax (quoteTwo M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)) (by omega)
    exact third tr chain _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem withThree (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+16*(l+1) := by
  refine compactEleven M hs a size reach e c ei onto entry v depth bad earlier _ ?_ (by omega)
  intro _ multi P R p3 p5 _
  obtain ⟨A,B,C,ca,cb,cc,cover,cop,cap⟩:=threeCells M reach e c ei onto l (v.length-1)
    (by omega) small (fun u h => earlier u (by omega)) multi
  exact triPrice M hs reach a e c onto entry l (fun u h => earlier u (by omega))
    A B C ca cb cc cover cop cap P R p3 p5

#print axioms compactEleven
#print axioms withThree
end LongReturns.Window55
