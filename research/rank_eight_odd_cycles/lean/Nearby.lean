import NearWindow
import OddCycle

/-! The smaller cases for ranks eleven and nine. Prices for
the odd-cycle estimate and the actual route can use different words. -/
namespace LongReturns.Window54
open Finset ChromaticFive LowWord.Reuse OrbitWindow SaturatedRows NearWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxHeartbeats 2200000 in
theorem elevenMiddle99 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 11≤Fintype.card Q) (n : Fintype.card Q≤99)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 40≤v.length) (hi : v.length≤45) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9491 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 11) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 11 30 39 117 212
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 10 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤9 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 10 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length≤47:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤396 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤8 ∧ PairIn M 8 306:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 9 11 (by decide) (by decide) (by decide) e c entry onto 117 small
      have q:=reuse M hs [a] 8 11 6 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 9 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 212 first large
      have p:=LowWord.localPrice M hs [a] 8 11 (by decide) (by decide) (by decide) e c entry onto 212 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
  obtain ⟨u8,l8,r8,p8⟩:=result
  have p10:=start M hs u 10 (by decide) (by omega) ru
  have p9:=reuse M hs [a] 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p10
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs [a] 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs [a] 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) ru _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) u ru _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  simp only [List.length_singleton] at l6 l5 l4 l3 l2 wl
  exact ⟨w,sync_of_one M hw,by omega⟩

set_option maxHeartbeats 2200000 in
theorem nineMiddle47 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (ge : 9≤Fintype.card Q) (n : Fintype.card Q≤47)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 9→Q) (c : Q→Fin 9) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 19≤v.length) (hi : v.length≤20) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2066 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 9) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 3 13 18 54 92
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤8:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 9)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 9))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤8:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 8 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤7 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 8 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length≤22:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤176 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤6 ∧ PairIn M 6 140:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 7 9 (by decide) (by decide) (by decide) e c entry onto 54 small
      have q:=reuse M hs [a] 6 9 4 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 7 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 92 first large
      have p:=LowWord.localPrice M hs [a] 6 9 (by decide) (by decide) (by decide) e c entry onto 92 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp at bl;omega,eq⟩
  obtain ⟨z,zl,rz,p6⟩:=result
  obtain ⟨z5,l5,r5⟩ := advanceOdd M 6 _ p6 z rz
  have p5 := reuse M hs [a] 5 9 2 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
  obtain ⟨z4,l4,r4⟩ := advanceOdd M 5 _ p5 z5 r5
  have p4 := reuse M hs u 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ru _ p5
  have p3 := reuse M hs z 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p4
  have p8:=start M hs u 8 (by decide) (by omega) ru
  have p7:=reuse M hs [a] 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p8
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 z4 r4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) u ru _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  simp only [List.length_singleton] at l4 l3 l2 wl
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms elevenMiddle99
#print axioms nineMiddle47
end LongReturns.Window54
