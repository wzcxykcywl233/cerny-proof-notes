import NearWindow

/-! The two branches of near-window compression must retain their own
rank-six prefixes. The final pair uses a separate seven-point price. -/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem middle31 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 8→Q) (c : Q→Fin 8) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=31 ∧ 11≤v.length ∧ v.length≤12) ∨
      (Fintype.card Q=32 ∧ v.length=13))
    (finish : ∀ (_rank8 : (univ.image (fun q => M.step q a)).card≤8) (B7 B5 B4 B3 : ℕ),
      PairIn M 7 B7 → PairIn M 5 B5 → PairIn M 4 B4 → PairIn M 3 B3 →
      ∀ z5 : List α, (univ.image (fun q => M.evalFrom q z5)).card≤5 →
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤z5.length+2*B5+B4+2*B3+B7+Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 8) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 31≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<8+3*l ∧ n<8+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+6)+1+2*(j+1)+(d+1)≤C ∧ n-(m+7)+1+2*(j+1)+(n-7+1+1+(d+1))≤C ∧
      3*(d+2+A)+6*(A+n-4)+11*n+(n+d-4)≤(n-1)^2+12 ∧
      3*(d+2+(n+d-4))+6*C+11*n+(n+d-4)≤(n-1)^2+12:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,hv⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,8,10,32,63,by decide⟩
      · exact ⟨2,8,11,34,59,by decide⟩
    · rw [q,hv]
      exact ⟨1,9,12,37,59,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
    jm lm md third room aa ab ca cb
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤7:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 8)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 8))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤7:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤8:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have first:=oneMissing (by decide) M hs a e c onto entry h s gate bad
  have keep (B : ℕ) (turn : Turn M e 7 B) :
      ∃ y : List α, y.length≤u.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤6 := by
    obtain ⟨y,X,yl,xc,xs⟩:=continueAt M e 7 B (by decide) turn u R low lands
    have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=xs q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact ⟨y,yl,(card_le_card sub).trans (card_image_le.trans xc)⟩
  have ul : u.length=d+2:=by simp [u,hl,d]
  have p7:=start M hs u 7 (by decide) (by omega) ru
  have result (t Y : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤6)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤5) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p5 : PairIn M 5 (t+n-2))
      (budget : 3*Y+6*t+11*n+(n+d-4)≤(n-1)^2+12) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2:=by
    have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) ra _ p5
    have p3:=reuse M hs y 3 6 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) ry _ p4
    obtain ⟨w,hw,b⟩:=finish ra _ _ _ _ p7 p5 p4 p3 _ rz
    simp only [List.length_singleton] at b
    exact ⟨w,hw,by change w.length≤(n-1)^2;omega⟩
  rcases one with fast|held
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 6 8 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 6 _ p _ ry
    refine result (A+n-4) (d+2+A) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    have p:=LowWord.localPrice M hs [a] 5 8 (by decide) (by decide) (by decide) e c entry onto C held
    refine result C (d+2+(n+d-4)) y z ry rz (by omega) (by omega) ?_ bigB
    intro f fi
    obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
    exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩

#print axioms middle31
end LongReturns.NearWindow
