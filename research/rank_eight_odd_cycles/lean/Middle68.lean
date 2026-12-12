import NearWindow
import OddCycle

/-! Odd-cycle closing with two separately priced return branches.
The intermediate rank-eight word is retained for the four-set price. -/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance68 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem tenMiddle68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=68 ∧ 26≤v.length ∧ v.length≤30) ∨
      (Fintype.card Q=67 ∧ 28≤v.length ∧ v.length≤29)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4488 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 67≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<10+3*l ∧ n<10+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+8)+1+2*(j+1)+(d+1)≤C ∧ n-(m+9)+1+2*(j+1)+(n-9+1+1+(d+1))≤C ∧
      6*(d+2+A)+13*(A+n-6)+28*n+d≤4488+63 ∧
      6*(d+2+(n+d-6))+13*C+28*n+d≤4488+63:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,lo,hi⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨9,20,25,74,143,by decide⟩
      · exact ⟨7,20,26,76,139,by decide⟩
      · exact ⟨5,20,27,78,135,by decide⟩
      · exact ⟨3,20,28,80,131,by decide⟩
      · exact ⟨1,20,29,82,127,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,20,27,78,131,by decide⟩
      · exact ⟨2,20,28,80,127,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤9:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 10)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 10))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤9:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤10:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 9 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤8 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 9 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p9:=start M hs u 9 (by decide) (by omega) ru
  have result (t Y : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤8)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤7) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p7 : PairIn M 7 (t+n-4))
      (budget : 6*Y+13*t+28*n+d≤4488+63) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4488:=by
    obtain ⟨z6,l6,r6⟩:=advance68 M 7 _ p7 z rz
    have p6:=reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
    obtain ⟨z5,l5,r5⟩:=advance68 M 6 _ p6 z6 r6
    have p5:=reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
    obtain ⟨z4,l4,r4⟩:=advance68 M 5 _ p5 z5 r5
    have p4:=reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
    obtain ⟨z3,l3,r3⟩:=advance68 M 4 _ p4 z4 r4
    have p3:=reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
    obtain ⟨z2,l2,r2⟩:=advance68 M 3 _ p3 z3 r3
    have p2:=OddCycle.ten M hs (by omega) [a] ra _ _ _ _ p3 p5 p7 p9
    obtain ⟨w,b,hw⟩:=advance68 M 2 _ p2 z2 r2
    simp only [List.length_singleton] at l5 l4 l3 l2 b
    exact ⟨w,sync_of_one M hw,by omega⟩
  rcases one with fast|held
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
    refine result (A+n-6) (d+2+A) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    have p:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto C held
    refine result C (d+2+(n+d-6)) y z ry rz (by omega) (by omega) ?_ bigB
    intro f fi
    obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
    exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩

#print axioms tenMiddle68
end LongReturns.NearWindow
