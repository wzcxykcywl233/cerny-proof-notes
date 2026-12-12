import NearWindow

/-!
# The remaining price configurations for 34 states and a rank-eight letter

A necessary condition for a slow strongly connected machine. No existence
or optimality assertion about the surviving configurations is made.
-/
namespace LongReturns.NearWindow
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
theorem eightMiddle (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (n : Fintype.card Q=34)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 8→Q) (c : Q→Fin 8) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (lo : 13≤v.length) (hi : v.length≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1089 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 8) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have one:=middleTurns M hs a reach (by decide) e c ei onto entry v bad earlier 3 9 12 38 68
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
  have ul : u.length≤16:=by simp only [u,List.length_cons];omega
  have result : ∃ z : List α,z.length≤128 ∧
      (univ.image (fun q => M.evalFrom q z)).card≤5 ∧ PairIn M 5 100:=by
    rcases one with small|large
    · obtain ⟨y,yl,ry⟩:=keep _ small
      have p:=LowWord.localPrice M hs [a] 6 8 (by decide) (by decide) (by decide) e c entry onto 38 small
      have q:=reuse M hs [a] 5 8 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
      obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 6 _ p _ ry
      refine ⟨y++t,?_,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red,?_⟩
      · simp [n] at tl ⊢;omega
      · intro f fi
        obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
        exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
    · obtain ⟨z,zl,red⟩:=prefixCost M a e c entry (by decide) h s gate bad _ 68 first large
      have p:=LowWord.localPrice M hs [a] 5 8 (by decide) (by decide) (by decide) e c entry onto 68 large
      refine ⟨z,by omega,red,?_⟩
      intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=p f fi
      exact ⟨i,i',ne,b,by simp [n] at bl;omega,eq⟩
  obtain ⟨z,zl,rz,p5⟩:=result
  obtain ⟨y,yl,ry⟩:=keep _ first
  have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) ra _ p5
  have p3:=reuse M hs y 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) ry _ p4
  obtain ⟨w,wl,rw⟩:=ChromaticFive.drop M 5 _ p5 _ rz
  have r4 : (univ.image (fun q => M.evalFrom q (z++w))).card≤4:=by
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using rw
  obtain ⟨x,hx,xl⟩:=SixPrice.finish M hs (by omega) _ r4 _ _ p4 p3
  simp only [List.length_append,List.length_singleton] at xl
  exact ⟨x,hx,by omega⟩

def gap (d K L : ℕ) : Prop :=
  (d=22 ∧ K=13 ∧ L=6) ∨
  (d=23 ∧ (K=12 ∨ K=13) ∧ L=6) ∨
  (d=24 ∧ K=13 ∧ L=5) ∨
  (d=24 ∧ K=14 ∧ L=4) ∨
  (d=25 ∧ K=14 ∧ L=4) ∨
  (d=26 ∧ K=14 ∧ L=3) ∨
  (d=26 ∧ K=15 ∧ L=2) ∨
  (d=27 ∧ K=15 ∧ L=2)

set_option maxHeartbeats 3200000 in
private theorem budget (d K L : ℕ) (ld : 15≤d) (hd : d≤27) (lk : L≤K) (kd : K≤d)
    (pos : 1≤L) (phys : 2*K+L≤32) (win : d+L≤29)
    (slow : 1089<15*d+4*(K+L)+7*toll K L+380) : gap d K L := by
  unfold toll at slow
  unfold gap
  have ge : 22≤d := by omega
  have low : 12≤K := by omega
  have upper : K≤15 := by omega
  interval_cases K <;> interval_cases d <;> norm_num <;> omega

theorem necessary34 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (n : Fintype.card Q=34)
    (slow : ¬∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤1089) :
    ∃ (e : Fin 8→Q) (c : Q→Fin 8), Function.Injective e ∧ Function.Surjective c ∧
      (∀ q,M.step q a=e (c q)) ∧ ∃ (v : List α) (l k : ℕ),
      ¬Function.Injective (ret M e c v) ∧
      (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) ∧
      l≤k ∧ k<v.length ∧ Trans M e c k ∧ Two M e c l k ∧ gap v.length (k+1) (l+1) := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 8 (by decide) rank
  have late : 15≤v.length:=by
    by_contra! short
    by_cases lo : 13≤v.length
    · exact slow (eightMiddle M hs a n reach e c ei onto entry v bad earlier lo (by omega))
    obtain ⟨w,hw,wl⟩:=eightEarly M hs (by omega) [a] _ rank.le small
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact slow ⟨w,hw,by omega⟩
  obtain ⟨l,k,lk,smallK,tr,two,phys,window⟩:=jointMenu M reach e c v bad earlier
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega)
  obtain ⟨w,hw,wl⟩:=eightCost M hs a e c entry onto (by omega) l k lk
    (fun _ h => earlier _ (h.trans_lt smallK)) tr two v bad
  simp only [Fintype.card_fin] at phys window
  have high : 1089<w.length:=by by_contra! fail; exact slow ⟨w,hw,fail⟩
  exact ⟨e,c,ei,onto,entry,v,l,k,bad,earlier,lk,smallK,tr,two,
    budget _ _ _ late (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

#print axioms eightMiddle
#print axioms necessary34
end LongReturns.NearWindow
