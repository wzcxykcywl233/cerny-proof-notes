import EightLate

/-! Reuse of the same three initial return lengths at ranks nine and ten. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem afterDrop (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

theorem threeStops (M : DFA α Q) (hs : M.IsSynchronizing)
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
      PairIn M (r-3) (toll K L+(v.length+1)+1+(Fintype.card Q-(r-5))) := by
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
  obtain ⟨first,_⟩ := turns M a e c entry (by simp;omega) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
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
    by omega,(project _ _ landsY).trans (by omega),by omega,zr,p⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

theorem nineLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 9 → Q) (c : Q → Fin 9) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-8) (late : (Fintype.card Q-9)/2+1<v.length)
    (lower : 9≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+876≤267*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r9,xl,rx,yl,ry,zl,rz,p6⟩ :=
    threeStops M hs reach 9 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) r9 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs x 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l4 wl
  have price : w.length≤22*v.length+4*(K+L)+11*toll K L+18*Fintype.card Q-3 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

theorem tenLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 10 → Q) (c : Q → Fin 10) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-9) (late : (Fintype.card Q-10)/2+1<v.length)
    (lower : 10≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+1543≤387*Fintype.card Q := by
  obtain ⟨K,L,x,y,z,phys,window,r10,xl,rx,yl,ry,zl,rz,p7⟩ :=
    threeStops M hs reach 10 (by decide) a e c entry v bad perm (by omega) late
  obtain ⟨z6,l6,r6⟩ := afterDrop M 7 _ p7 z rz
  have p6 := reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p7
  obtain ⟨z5,l5,r5⟩ := afterDrop M 6 _ p6 z6 r6
  have p5 := reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨z4,l4,r4⟩ := afterDrop M 5 _ p5 z5 r5
  have p4 := reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_singleton] at l5 l4 wl
  have price : w.length≤29*v.length+7*(K+L)+15*toll K L+29*Fintype.card Q-28 := by omega
  unfold toll at price
  exact ⟨w,hw,by omega⟩

#print axioms threeStops
#print axioms nineLinear
#print axioms tenLinear
end LongReturns.OrbitWindow
