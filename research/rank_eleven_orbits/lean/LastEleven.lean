import SplitEleven

/-! Separate the two-orbit condition from the coarse ambient state count.
At 95 states this leaves only an estimate on the last pair for three orbits. -/
namespace LongReturns.SplitEleven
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


theorem quoteTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) (chain : Two M e c k k)
    (x : List α) (rx : (univ.image (fun q => M.evalFrom q x)).card≤10) (ge : 11≤Fintype.card Q)
    (B C D E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p4 : PairIn M 4 D) (p7 : PairIn M 7 E) (p9 : PairIn M 9 F)
    (cross : D+29*(k+1)≤B+C) (room : D+Fintype.card Q+E+F+x.length≤B+1) :
    PairIn M 2 (B+C+Fintype.card Q) := by
  obtain ⟨U,pos,neg,small,st⟩:=smallSide M e c k perm miss
  by_cases hit : Cross M e D U
  · have across:=fill M a e c entry k perm chain U pos neg st _ hit
    have ub : U.card*Uᶜ.card-1≤29 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    have paint:=OddCycle.pull M e _ _ (OddCycle.sixPaint M B C p3 p5)
    obtain ⟨col,ok⟩:=paint U (by omega)
    let X:=U.filter (fun i => col i=0)
    have sub : X⊆U:=filter_subset _ _
    apply pairSign M hs reach a e c onto entry (B+C) U pos X sub
    · intro i hi j hj
      exact ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · intro i hi j hj
      obtain ⟨a,b⟩:=mem_sdiff.mp hi
      obtain ⟨c,d⟩:=mem_sdiff.mp hj
      have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
      have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
      exact ok i a j c (by omega)
    · intro i hi j hj
      exact inc (across i hi j hj) ((Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) D).trans cross)
  have better : PairIn M 3 (D+Fintype.card Q) := by
    rcases oneSide M e ei D p4 U hit with left|right
    · exact threeCost M hs reach a e c ei onto entry D p4 U pos left hit
    have no : ¬Cross M e D Uᶜ := by
      rintro ⟨u,hu,v,hv,h⟩
      exact hit ⟨v,by simpa using hv,u,hu,h.symm⟩
    exact threeCost M hs reach a e c ei onto entry D p4 Uᶜ neg right no
  exact relax (OddCycle.ten M hs (by omega) x rx _ _ _ _ better p5 p7 p9) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem at95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=95)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length=29) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (third : ¬Trans M e c 28 → ¬Two M e c 28 28 → ∀ B C E F : ℕ,
       PairIn M 3 B → PairIn M 5 C → PairIn M 7 E → PairIn M 9 F →
       PairIn M 2 (B+C+E+F+2+Fintype.card Q)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8834 := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=28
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
  have p2 : PairIn M 2 ((10*d+21*n-103)+(2*d+6*n-22)+(d+4*n-22)+(d+2*n-14)+2+n) := by
    by_cases tr : Trans M e c k
    · exact relax (primeFinal M a e c entry v bad k lo good tr) (by omega)
    by_cases chain : Two M e c k k
    · exact relax (quoteTwo M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)) (by omega)
    exact third tr chain _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms quoteTwo
#print axioms at95
end LongReturns.SplitEleven
