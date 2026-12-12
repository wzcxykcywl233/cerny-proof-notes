import ExtraStops

/-! The odd-cycle estimate at the two next boundaries, with the
fourth local price supplied by the two-orbit case distinction. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDrop (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

private theorem close (M : DFA α Q) (u : List α)
    (r4 : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (B C D : ℕ) (p4 : PairIn M 4 B) (p3 : PairIn M 3 C) (p2 : PairIn M 2 D) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤u.length+B+C+D := by
  obtain ⟨u3,l3,r3⟩:=afterDrop M 4 _ p4 u r4
  obtain ⟨u2,l2,r2⟩:=afterDrop M 3 _ p3 u3 r3
  obtain ⟨w,wl,rw⟩:=afterDrop M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M rw,by omega⟩

private theorem capNine (n d K L A W J : ℕ) (lo : 9≤n) (phys : 2*K+L≤n-9+6)
    (window : d+L≤n-9+3) (which : adjustment n 9 K L A W J) :
    5*(20*d+3*A+10*W+12*n+13+5*J)+772≤239*n := by
  unfold adjustment toll at which
  omega

private theorem capTen (n d K L A W J : ℕ) (lo : 10≤n) (phys : 2*K+L≤n-10+6)
    (window : d+L≤n-10+3) (which : adjustment n 10 K L A W J) :
    26*d+7*A+13*W+21*n-1+6*J+271≤69*n := by
  unfold adjustment toll at which
  omega

set_option maxHeartbeats 1000000 in
theorem nineExtraLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+772≤239*Fintype.card Q := by
  obtain ⟨K,L,A,W,J,x,y,z,phys,window,which,r9,xl,rx,yl,ry,zl,rz,p6,p5,_,seven⟩ :=
    extraStops M hs reach 9 (by decide) lower a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z rz
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs x 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  have nine : Turn M e 9 (v.length+1):=by
    intro V hv
    have eq : V=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hv])
    subst V
    refine ⟨v++[a],ret M e c v,by simp,?_,?_⟩
    · intro i;rw [DFA.evalFrom_of_append];exact entry _
    · by_contra! no
      exact bad (fun x y h => by by_contra ne;exact no x (mem_univ _) y (mem_univ _) ne h)
  have p2:=sevenNine M hs a e c entry _ _ _ _ p3 p5 seven nine
  obtain ⟨w,hw,wl⟩ := close M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at wl
  have price : w.length≤20*v.length+3*A+10*W+12*Fintype.card Q+13+5*J := by omega
  have b:=capNine _ _ _ _ _ _ _ lower phys window which
  exact ⟨w,hw,by omega⟩

theorem nineLate47 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (size : Fintype.card Q=47) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=nineExtraLinear M hs reach a e c entry v bad perm hi late (by omega)
  rw [size] at wl ⊢
  exact ⟨w,hw,by norm_num;omega⟩

set_option maxHeartbeats 1000000 in
theorem tenExtraLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+271≤69*Fintype.card Q := by
  obtain ⟨K,L,A,W,J,x,y,z,phys,window,which,r10,xl,rx,yl,ry,zl,rz,p7,p6,nine,_⟩ :=
    extraStops M hs reach 10 (by decide) lower a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDrop M 7 _ p7 z rz
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  have u:=OddCycle.pull M e _ _ (OddCycle.eightPaint M _ _ _ p3 p5 p7)
  have p2:=OddCycle.pay M hs e c [a] entry _ (OddCycle.turnStep M e 8 _ _ (by decide) u nine)
  obtain ⟨w,hw,wl⟩ := close M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤26*v.length+7*A+13*W+21*Fintype.card Q-1+6*J := by omega
  have b:=capTen _ _ _ _ _ _ _ lower phys window which
  exact ⟨w,hw,by omega⟩

theorem tenLate68 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (size : Fintype.card Q=68) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad perm hi late (by omega)
  rw [size] at wl ⊢
  exact ⟨w,hw,by norm_num;omega⟩

#print axioms nineExtraLinear
#print axioms tenExtraLinear
#print axioms nineLate47
#print axioms tenLate68
end LongReturns.OrbitWindow
