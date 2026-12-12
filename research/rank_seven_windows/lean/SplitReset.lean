import SplitTurns
import RankReuse

/-! The nontransitive middle window at twenty-two states. -/
namespace LongReturns.SplitWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem afterTurns (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=22) (e : J→Q) (c : Q→J)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (h : List α) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) (hl : h.length=9)
    (one : Turn M e 6 15 ∨ Turn M e 5 43) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤435:=by
  classical
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤6:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset J).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset J)))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have r6 : (univ.image (fun q => M.evalFrom q u)).card≤6:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have result : ∃ z : List α,z.length≤80 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤4 ∧ PairIn M 4 64:=by
    rcases one with small|large
    · obtain ⟨z,X,zl,xc,xs⟩:=continueAt M e 6 15 (by decide) small u R low lands
      have r5 : (univ.image (fun q => M.evalFrom q z)).card≤5:=by
        have sub : univ.image (fun q => M.evalFrom q z)⊆X.image e:=by
          intro p hp
          obtain ⟨q,_,rfl⟩:=mem_image.mp hp
          obtain ⟨i,hi,eq⟩:=xs q
          exact mem_image.mpr ⟨_,hi,eq.symm⟩
        exact (card_le_card sub).trans (card_image_le.trans xc)
      have r7 : (univ.image (fun q => M.evalFrom q [a])).card≤7:=by
        have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
          intro p hp
          obtain ⟨q,_,rfl⟩:=mem_image.mp hp
          exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
        exact (card_le_card sub).trans (card_image_le.trans (by simp))
      have p5:=LowWord.localPrice M hs [a] 5 7 (by decide) (by decide) (by decide) e c entry onto 15 small
      have p4:=reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide) (by decide) (by decide) r7 _ p5
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 5 _ p5 _ r5
      refine ⟨z++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp [u,n] at zl tl ⊢;omega
      · intro f fi
        obtain ⟨i,j,d,r,rl,eq⟩:=p4 f fi
        exact ⟨i,j,d,r,by simp [n] at rl;omega,eq⟩
    · have first:=sixTurn M hs a e c onto entry h s gate bad
      obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad 27 43
        (by simpa [J,n,hl] using first) (by simpa [J] using large)
      have p4:=LowWord.localPrice M hs [a] 4 7 (by decide) (by decide) (by decide) e c entry onto 43 large
      exact ⟨z,by simpa [hl] using zl,by simpa [J] using red,by simpa [n] using p4⟩
  obtain ⟨z,zl,r4,p4⟩:=result
  have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨w,hw,wl⟩:=SixPrice.finish M hs (by omega) z r4 _ _ p4 p3
  exact ⟨w,hw,by simp [u,n,hl] at wl;omega⟩

set_option maxHeartbeats 900000 in
theorem nonFull22 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=22) (reach : ∀ q r : Q,∃ w : List α,M.evalFrom q w=r)
    (e : J→Q) (c : Q→J) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) (vl : v.length=8)
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (miss : ¬∀ i r : J,∃ w : List (Letter α 7),(action M e c 7).evalFrom i w=r) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤435:=by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : J) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=9:=by simp [h,vl]
  apply afterTurns M hs a n e c onto entry h s gate bad hl
  have coll : ∃ x y : J,x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset J:={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c 2
  have perm (u : List α) (ul : u.length≤7) :=earlier u (by omega)
  have ip (b : Letter α 2) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans (by decide))
  by_cases out : ∀ i : J,∃ w : List (Letter α 2),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset J) (hc : H.card=Fintype.card J-6) :
        ∃ w : List (Letter α 2),cost fee w≤6 ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F:=by
      obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by simpa using hc)
      obtain ⟨w,wl,d⟩:=out i
      have lim (t : List (Letter α 2)) : cost fee t≤t.length*3:=by
        induction t with
        | nil => simp
        | cons b t ih =>
          simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
          have :=b.property
          omega
      exact ⟨w,by have :=lim w;omega,by simpa using d⟩
    have step:=fromAvoid M e D fee ip (realize M a e c entry 2) h s gate x y ne hit 6 6 avoid
    simpa only [hl] using step
  · right
    push Not at out
    obtain ⟨i,stay⟩:=out
    obtain ⟨U,un,uf,su⟩:=trapped D F fc i stay
    have proper : U≠univ:=by
      intro eq;have b:=card_le_card uf;rw [eq,card_univ,Fintype.card_fin] at b;omega
    obtain ⟨_,rich,only⟩:=inherit M reach e c ei onto 2 7 (by decide)
      (by rw [n,Fintype.card_fin];decide) perm miss U un proper su
    have first:=sixTurn M hs a e c onto entry h s gate bad
    exact fiveTurn M a reach e c ei entry 2 7 (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ first 43 (by omega) (by omega)

#print axioms afterTurns
#print axioms nonFull22
end LongReturns.SplitWindow
