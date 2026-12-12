import OddCycle
import NineTenLate

/-! At rank nine, the price of the final pair uses both odd turns
on the nine labels. At rank ten it uses the first one-hole turn.
Both are priced in the same two radii as the actual prefix. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDrop (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

theorem oddStops (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (lo : 6≤r)
    (a : α) (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-r+1) (late : (Fintype.card Q-r)/2+1<v.length) :
    ∃ (K L : ℕ) (x y z : List α),
      2*K+L≤Fintype.card Q-r+6 ∧ v.length+L≤Fintype.card Q-r+3 ∧
      (univ.image (fun q => M.evalFrom q [a])).card≤r ∧
      x.length≤v.length+2 ∧ (univ.image (fun q => M.evalFrom q x)).card≤r-1 ∧
      y.length≤2*v.length+3+K+L ∧ (univ.image (fun q => M.evalFrom q y)).card≤r-2 ∧
      z.length≤3*v.length+4+K+L+toll K L ∧ (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      PairIn M (r-3) (toll K L+(v.length+1)+1+(Fintype.card Q-(r-5))) ∧
      Turn M e (r-1) (K+L+(v.length+1)) ∧
      Turn M e (r-2) (toll K L+(v.length+1)) := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];exact hi) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,zr⟩,p⟩ := bounds M hs a r lo e c entry onto l k lk good tr two v bad
  let X := univ.image (ret M e c v)
  have low : X.card≤r-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin r)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,second⟩ := turns M a e c entry (by simp;omega) l k lk good tr two v bad
  rw [Fintype.card_fin] at first second
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (r-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin r))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  refine ⟨k+1,l+1,x,y,z,by omega,by omega,?_,xl.le,(project _ _ lands).trans low,
    by omega,(project _ _ landsY).trans (by omega),by omega,zr,p,first,second⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

private theorem close (M : DFA α Q) (u : List α)
    (r4 : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (B C D : ℕ) (p4 : PairIn M 4 B) (p3 : PairIn M 3 C) (p2 : PairIn M 2 D) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤u.length+B+C+D := by
  obtain ⟨u3,l3,r3⟩:=afterDrop M 4 _ p4 u r4
  obtain ⟨u2,l2,r2⟩:=afterDrop M 3 _ p3 u3 r3
  obtain ⟨w,wl,rw⟩:=afterDrop M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M rw,by omega⟩

theorem sevenNine (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (B C D E : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (t7 : Turn M e 7 D) (t9 : Turn M e 9 E) :
    PairIn M 2 (B+C+D+E+[a].length+Fintype.card Q-1) := by
  have s:=OddCycle.pull M e _ _ (OddCycle.sixPaint M _ _ p3 p5)
  have t:=OddCycle.turnStep M e 6 _ _ (by decide) s t7
  have u:=OddCycle.turnStep M e 8 _ _ (by decide) t t9
  exact OddCycle.pay M hs e c [a] entry _ (fun X h => u X (by omega))

set_option maxHeartbeats 1000000 in
theorem nineOddLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+787≤244*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r9,xl,rx,yl,ry,zl,rz,p6,_,seven⟩ :=
    oddStops M hs reach 9 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) r9 _ p6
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
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤20*v.length+3*(K+L)+10*toll K L+17*Fintype.card Q-2 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

set_option maxHeartbeats 1000000 in
theorem tenOddLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1379≤351*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r10,xl,rx,yl,ry,zl,rz,p7,nine,_⟩ :=
    oddStops M hs reach 10 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDrop M 7 _ p7 z rz
  have p6 := reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p7
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  have u:=OddCycle.pull M e _ _ (OddCycle.eightPaint M _ _ _ p3 p5 p7)
  have p2:=OddCycle.pay M hs e c [a] entry _ (OddCycle.turnStep M e 8 _ _ (by decide) u nine)
  obtain ⟨w,hw,wl⟩ := close M _ r4 _ _ _ p4 p3 p2
  simp only [List.length_singleton] at l5 l4 wl
  have price : w.length≤26*v.length+7*(K+L)+13*toll K L+27*Fintype.card Q-25 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

#print axioms oddStops
#print axioms sevenNine
#print axioms nineOddLinear
#print axioms tenOddLinear
end LongReturns.OrbitWindow
