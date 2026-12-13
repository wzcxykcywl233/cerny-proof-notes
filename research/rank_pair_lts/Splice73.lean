import Close74

/-! Rerun the two tail estimates with weaker constants on smaller components. -/

/-! Reuse the prime two-orbit tail on eleven labels. If the shorter
radius is transitive, use the direct odd prime price there. Otherwise
the old cross-edge lemma costs only 9K+29L plus the physical test. -/
namespace LongReturns.OrbitWindow
open SplitWindow (relax)
open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance70 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
theorem late70 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 70≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+370≤74*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,rz⟩,p8⟩ := bounds M hs a 11 (by decide) e c entry onto l k lk good tr two v bad
  let X := univ.image (ret M e c v)
  have low : X.card≤11-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,_⟩ := turns M a e c entry (by simp) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (11-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin 11))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := (project _ _ lands).trans low
  have ry : (univ.image (fun q => M.evalFrom q y)).card≤9 := (project _ _ landsY).trans (by omega)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 :=
    (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)
  let d := v.length
  let n := Fintype.card Q
  let K := k+1
  let L := l+1
  let T := min (2*K+3*L) (3*K+L)
  unfold toll at p8 zl
  have p8' : PairIn M 8 (d+n+T-4) := relax p8 (by omega)
  obtain ⟨z7,l7,r7⟩ := advance70 M 8 _ p8' z rz
  have p7 : PairIn M 7 (d+2*n+T-7) :=
    relax (reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p8') (by rw [List.length_singleton];omega)
  obtain ⟨z6,l6,r6⟩ := advance70 M 7 _ p7 z7 r7
  have p6 : PairIn M 6 (d+3*n+T-8) :=
    relax (reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨z5,l5,r5⟩ := advance70 M 6 _ p6 z6 r6
  have p5 : PairIn M 5 (2*d+4*n+T-7) :=
    relax (reuse M hs x 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) rx _ p6) (by omega)
  obtain ⟨z4,l4,r4⟩ := advance70 M 5 _ p5 z5 r5
  let D := 4*d+K+L+T+6*n-5
  have p4 : PairIn M 4 D :=
    relax (Seven56.twoWords M hs 4 (by decide) (by omega) y [a] ry r11 _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨z3,l3,r3⟩ := advance70 M 4 _ p4 z4 r4
  let B := 9*d+2*K+2*L+3*T+9*n-5
  have p3 : PairIn M 3 B :=
    relax (Seven56.threeExtra M hs 3 (by decide) (by omega) z7 x r7 rx _ p4) (by omega)
  have head : z3.length+27≤12*d+2*K+2*L+6*T+16*n := by omega
  have goodL (u : List α) (h : u.length≤l) := good u (h.trans lk)
  have prices : ∃ s : ℕ,PairIn M 2 s ∧ z3.length+B+s+370≤74*n := by
    by_cases connected : Trans M e c l
    · exact ⟨_,primeFinal M a e c entry v bad l (by omega) goodL connected,by omega⟩
    obtain ⟨U,pos,neg,stable⟩:=partition M e c l k connected
    have coll : ∃ i j : Fin 11,i≠j ∧ ret M e c v i=ret M e c v j := by
      by_contra! avoid
      exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
    obtain ⟨i,j,ij,hit⟩:=coll
    have ed : Cheap M (v.length+1) (e i) (e j) :=
      ⟨v++[a],by simp,by rw [gate,gate,hit]⟩
    refine ⟨n+d+9*K+29*L,?_,by omega⟩
    intro f _
    refine ⟨0,1,by decide,?_⟩
    obtain ⟨w,wl,h⟩:=twoTail M a e c entry (by decide) k good tr U pos neg l lk stable two
      _ i j ij ed (f 0) (f 1)
    have ub : U.card*Uᶜ.card-1≤29 := by
      have cc:=U.card_le_univ
      rw [card_compl,Fintype.card_fin]
      rw [Fintype.card_fin] at cc
      interval_cases hU : U.card <;> decide
    have := Nat.mul_le_mul_right (l+1) ub
    simp only [Fintype.card_fin] at wl
    exact ⟨w,by omega,h⟩
  obtain ⟨s,h2,ts⟩:=prices
  obtain ⟨z2,l2,r2⟩ := advance70 M 3 _ p3 z3 r3
  obtain ⟨w,wl,hw⟩ := advance70 M 2 _ h2 z2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms late70
end LongReturns.OrbitWindow


/-! One failed price at the entrance is paid for at the end. -/
namespace LongReturns.Seven56
open Window55
open NearWindow SplitEleven
open Finset SaturatedRows ChromaticFive LowWord.Reuse OrbitWindow
open SplitWindow (relax)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem rise63 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem middle63 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 63≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : (Fintype.card Q-11)/3+1<v.length) (bound : v.length≤(Fintype.card Q-11)/2+1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+350≤76*Fintype.card Q := by
  let n:=Fintype.card Q
  let d:=v.length
  let k:=(n-11)/3+1
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 11) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤10:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 11)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 11))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤11:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

  have ul : u.length=d+2:=by simp only [u,List.length_cons,hl,d]
  have good (w : List α) (h : w.length≤k) := earlier w (h.trans_lt lo)

  have two:=thirds M reach e c k k le_rfl (by rw [Fintype.card_fin];clear * - ge;omega) good
  let L:=2*k+1
  let H:=n-11-2*k
  have route (q : ℕ) (ub : q≤H) (p10 : PairIn M 10 (d+n-7-q))
      (cases' : q=H ∨ (q=0 ∧ ¬PairIn M 10 (L+v.length+3))) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+350≤76*n := by
    have p9 : PairIn M 9 (d+2*n-14-q) :=
      relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
        (by decide) (by decide) (by decide) ra _ p10) (by rw [List.length_singleton];clear * - ge ub;omega)
    obtain ⟨base9,bl,br⟩:=rise63 M 10 _ p10 u ru
    obtain ⟨u8,l8,r8⟩:=rise63 M 9 _ p9 base9 br
    let Y:=2*d+n-5-q
    let Z:=3*d+3*n-19-2*q
    let P:=d+3*n-19-q
    have l9 : base9.length≤Y := by clear * - ge ub lo bound bl ul;omega
    have zl : u8.length≤Z := by clear * - ge ub lo bound l8 l9;omega
    have pbig : n≤P := by clear * - ge ub lo bound;omega
    have p8 : PairIn M 8 P := relax (reuse M hs [a] 8 11 6 (by decide) (by clear * - ge;omega)
      (by decide) (by decide) (by decide) ra _ p9) (by rw [List.length_singleton];clear * - ge ub lo bound;omega)
    obtain ⟨u7,l7,r7⟩:=rise63 M 8 _ p8 u8 r8
    have p7 : PairIn M 7 (P+n-3) :=
      relax (reuse M hs [a] 7 11 4 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p8) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u6,l6,r6⟩:=rise63 M 7 _ p7 u7 r7
    have p6 : PairIn M 6 (P+2*n-4) :=
      relax (reuse M hs [a] 6 11 2 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ra _ p7) (by rw [List.length_singleton];clear * - ge pbig;omega)
    obtain ⟨u5,l5,r5⟩:=rise63 M 6 _ p6 u6 r6
    have p5 : PairIn M 5 (P+3*n+d-3) :=
      relax (reuse M hs u 5 10 1 (by decide) (by clear * - ge;omega)
        (by decide) (by decide) (by decide) ru _ p6) (by clear * - ge ul pbig;omega)
    obtain ⟨u4,l4,r4⟩:=rise63 M 5 _ p5 u5 r5
    have p4 : PairIn M 4 (P+5*n+d+Y-4) :=
      relax (twoWords M hs 4 (by decide) (by clear * - ge;omega) base9 [a] br ra _ p5)
        (by rw [List.length_singleton];clear * - ge l9 pbig;omega)
    obtain ⟨u3,l3,r3⟩:=rise63 M 4 _ p4 u4 r4
    have p3 : PairIn M 3 (2*P+7*n+2*d+Z+Y-4) :=
      relax (threeExtra M hs 3 (by decide) (by clear * - ge;omega) u7 u r7 ru _ p4) (by clear * - ge l7 zl ul pbig;omega)

    have pay (t s : ℕ) (h3 : PairIn M 3 t) (h2 : PairIn M 2 s)
        (ts : Z+P+(P+n-3)+(P+2*n-4)+(P+3*n+d-3)+(P+5*n+d+Y-4)+t+s+350≤76*n) :
        ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+350≤76*n := by
      obtain ⟨u2,l2,r2⟩:=rise63 M 3 _ h3 u3 r3
      obtain ⟨w,wl,hw⟩:=rise63 M 2 _ h2 u2 r2
      exact ⟨w,sync_of_one M hw,by clear * - ge zl l7 l6 l5 l4 l3 l2 ts wl;omega⟩
    rcases cases' with top|⟨zero,fail⟩
    · have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧
          t+s≤2*(2*P+7*n+2*d+Z+Y-4)+3*(k+1)+n := by
        by_cases tr : Trans M e c k
        · exact ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,by clear * - ge bound lo top;omega⟩
        exact lastPrices M hs reach a e c ei onto entry k good tr two
          u ru (by clear * - ge;omega) _ _ _ _ _ p3 p5 p4 p7 p9
          (by clear * - ge bound lo top;omega) (by clear * - ge bound lo top ul;omega)
      obtain ⟨t,s,h3,h2,ts⟩:=prices
      exact pay t s h3 h2 (by clear * - ge bound lo top ts;omega)
    rcases cheapTrap M hs reach a e c ei onto entry v bad k L le_rfl good two fail _
      (by clear * - ge lo bound zero;omega) p4 with hit|none
    · exact pay _ _ p3 hit (by clear * - ge bound lo zero;omega)
    exact pay _ _ none (OddCycle.ten M hs (by omega) u ru _ _ _ _ none p5 p7 p9)
      (by clear * - ge bound lo zero ul;omega)
  by_cases hp : PairIn M 10 (L+v.length+3)
  · exact route H le_rfl (relax hp (by clear * - ge bound lo;omega)) (Or.inl rfl)
  exact route 0 (Nat.zero_le _) (relax (start M hs u 10 (by decide) (by omega) ru)
    (by clear * - ge ul;omega)) (Or.inr ⟨rfl,hp⟩)

#print axioms middle63
end LongReturns.Seven56
