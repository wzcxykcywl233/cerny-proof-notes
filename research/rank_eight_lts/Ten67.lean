import CrossTen
import TenFrom68
import Middle69

/-! The rank-ten letter threshold at 67, including proper terminal components.
We retain the seven-set price independently of the eight-to-seven step. -/
namespace LongReturns.CrossTen
open Finset WeightedBallGrowth SaturatedRows OrbitWindow SplitWindow ChromaticFive LowWord.Reuse NearWindow Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1400000 in
theorem turnsTen (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ q t : Q,∃ w : List α,M.evalFrom q w=t)
    (big : 7≤10) (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (j l m A C : ℕ) (jm : j ≤ m) (lm : l ≤ m) (before : m<v.length)
    (third : Fintype.card Q<10+3*l) (room : Fintype.card Q<10+2*m+j)
    (first : m+1+(l+1)+(v.length+1)≤A) (cheap : 2*(j+1)+(v.length+1)≤A)
    (solo : Fintype.card Q-(m+(10-2))+1+2*(j+1)+(v.length+1)≤C)
    (both : Fintype.card Q-(m+(10-1))+1+2*(j+1)+
      (Fintype.card Q-(10-1)+1+1+(v.length+1))≤C) :
    Turn M e (10-1) A ∨ (Turn M e (10-2) C ∧
      PairIn M 7 ((Fintype.card Q-9+1+1+(v.length+1))+3*(j+1)+Fintype.card Q)) := by
  classical
  have perm (u : List α) (ul : u.length ≤ m) :=earlier u (by omega)
  by_cases miss : Trans M e c m
  · have two:=thirds M reach e c l m lm (by simpa using third) (fun u hu=>perm u (by omega))
    have turn:=(turns M a e c entry (by simp) l m lm perm miss two v bad).1
    rw [Fintype.card_fin] at turn
    exact Or.inl (loosen turn first)
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  have coll : ∃ x y : (Fin 10),x≠y ∧ s x=s y:=by
    by_contra! no
    exact bad (fun i j eq => by by_contra ne;exact no _ _ ne eq)
  obtain ⟨x,y,ne,hit⟩:=coll
  let F : Finset (Fin 10):={x,y}
  have fc : F.card=2:=card_pair ne
  let D:=action M e c j
  have ip (b : Letter α j) : Function.Injective (fun i => D.step i b):=perm _ (b.property.trans jm)
  by_cases out : ∀ i : (Fin 10),∃ w : List (Letter α j),w.length≤2 ∧ D.evalFrom i w∉F
  · left
    have avoid (H : Finset (Fin 10)) (hc : H.card=Fintype.card (Fin 10)-(10-1)) :
        ∃ w : List (Letter α j),cost fee w≤2*(j+1) ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F:=by
      obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by rw [Fintype.card_fin] at hc;omega)
      obtain ⟨w,wl,d⟩:=out i
      have lim (t : List (Letter α j)) : cost fee t≤t.length*(j+1):=by
        induction t with
        | nil => simp
        | cons b t ih =>
          simp only [cost_cons,fee,List.length_cons,Nat.succ_mul]
          have :=b.property
          omega
      exact ⟨w,(lim w).trans (Nat.mul_le_mul_right _ wl),by simpa using d⟩
    have step:=fromAvoid M e D fee ip (realize M a e c entry j) h s gate x y ne hit (10-1) (2*(j+1)) avoid
    exact loosen step (by omega)
  · right
    push Not at out
    obtain ⟨i,stay⟩:=out
    obtain ⟨U,un,uf,su⟩:=trapped D F fc i stay
    have proper : U≠univ:=by
      intro eq;have b:=card_le_card uf;rw [eq,card_univ,Fintype.card_fin] at b;omega
    obtain ⟨_,rich,only⟩:=inherit M reach e c ei onto j m jm
      (by simpa using room) perm miss U un proper su
    have back:=oneMissing big M hs a e c onto entry h s gate bad
    refine ⟨twoMissing big M a reach e c ei entry j m (fun u ul => perm u (by omega)) h s gate x y ne hit
      U un uf su rich only _ back C (by omega) (by omega),?_⟩
    have q := priceSeven M hs reach a e c onto entry j (fun u ul => perm u (by omega))
      U un su only _ back h (by omega) s gate x y ne hit uf
    rw [hl] at q
    exact q

private theorem advance67 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem tenMiddle67 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 10→Q) (c : Q→Fin 10) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (ranges : (Fintype.card Q=65 ∧ 27≤v.length ∧ v.length≤28) ∨
      (Fintype.card Q=66 ∧ 25≤v.length ∧ v.length≤29) ∨
      (Fintype.card Q=67 ∧ 23≤v.length ∧ v.length≤29)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 10) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let n:=Fintype.card Q
  let d:=v.length
  have size : 65≤n:=by unfold n;omega
  have choose : ∃ j l m A C : ℕ,
      j ≤ m ∧ l ≤ m ∧ m<d ∧ n<10+3*l ∧ n<10+2*m+j ∧
      m+1+(l+1)+(d+1)≤A ∧ 2*(j+1)+(d+1)≤A ∧
      n-(m+8)+1+2*(j+1)+(d+1)≤C ∧ n-(m+9)+1+2*(j+1)+(n-9+1+1+(d+1))≤C ∧
      6*(d+2+A)+3*(A+n-6)+10*((A+n-6)+n-4)+18*n+d≤4355+23 ∧
      6*(d+2+(n+d-6))+3*C+10*((n+d-6)+3*(j+1)+n)+18*n+d≤4355+23:=by
    unfold n d
    rcases ranges with ⟨q,lo,hi⟩|⟨q,lo,hi⟩|⟨q,lo,hi⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨4,19,26,75,127,by decide⟩
      · exact ⟨2,19,27,77,123,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨9,19,24,71,139,by decide⟩
      · exact ⟨7,19,25,73,135,by decide⟩
      · exact ⟨5,19,26,75,131,by decide⟩
      · exact ⟨3,19,27,77,127,by decide⟩
      · exact ⟨1,19,28,79,123,by decide⟩
    · rw [q]
      interval_cases h : v.length
      · exact ⟨14,20,22,68,151,by decide⟩
      · exact ⟨12,20,23,70,147,by decide⟩
      · exact ⟨10,20,24,72,143,by decide⟩
      · exact ⟨8,20,25,74,139,by decide⟩
      · exact ⟨6,20,26,76,135,by decide⟩
      · exact ⟨4,20,27,78,131,by decide⟩
      · exact ⟨2,20,28,80,127,by decide⟩
  obtain ⟨j,l,m,A,C,jm,lm,md,third,room,aa,ab,ca,cb,smallB,bigB⟩:=choose
  have one:=turnsTen M hs a reach (by decide) e c ei onto entry v bad earlier j l m A C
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
  have result (t Y P : ℕ) (y z : List α) (ry : (univ.image (fun q => M.evalFrom q y)).card≤8)
      (rz : (univ.image (fun q => M.evalFrom q z)).card≤7) (yl : y.length≤Y) (zl : z.length≤Y+t)
      (p7 : PairIn M 7 P)
      (budget : 6*Y+3*t+10*P+18*n+d≤4355+23) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355:=by
    obtain ⟨z6,l6,r6⟩:=advance67 M 7 _ p7 z rz
    have p6:=reuse M hs [a] 6 10 3 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p7
    obtain ⟨z5,l5,r5⟩:=advance67 M 6 _ p6 z6 r6
    have p5:=reuse M hs [a] 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p6
    obtain ⟨z4,l4,r4⟩:=advance67 M 5 _ p5 z5 r5
    have p4:=reuse M hs y 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) ry _ p5
    obtain ⟨z3,l3,r3⟩:=advance67 M 4 _ p4 z4 r4
    have p3:=reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
    obtain ⟨z2,l2,r2⟩:=advance67 M 3 _ p3 z3 r3
    have p2:=OddCycle.ten M hs (by omega) [a] ra _ _ _ _ p3 p5 p7 p9
    obtain ⟨w,b,hw⟩:=advance67 M 2 _ p2 z2 r2
    simp only [List.length_singleton] at l5 l4 l3 l2 b
    exact ⟨w,sync_of_one M hw,by omega⟩
  rcases one with fast|⟨held,price⟩
  · obtain ⟨y,yl,ry⟩:=keep _ fast
    have p:=LowWord.localPrice M hs [a] 8 10 (by decide) (by decide) (by decide) e c entry onto A fast
    have q:=reuse M hs [a] 7 10 5 (by decide) (by omega) (by decide) (by decide) (by decide) ra _ p
    obtain ⟨t,tl,red⟩:=ChromaticFive.drop M 8 _ p _ ry
    refine result (A+n-6) (d+2+A) ((A+n-6)+n-4) y (y++t) ry ?_ (by omega) ?_ ?_ smallB
    · simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using red
    · simp only [List.length_singleton,List.length_append] at tl ⊢
      omega
    · intro f fi
      obtain ⟨i,i',ne,b,bl,eq⟩:=q f fi
      exact ⟨i,i',ne,b,by simp only [List.length_singleton] at bl;omega,eq⟩
  · obtain ⟨y,yl,ry⟩:=keep _ first
    obtain ⟨z,zl,rz⟩:=prefixCost M a e c entry (by decide) h s gate bad _ C first held
    exact result C (d+2+(n+d-6)) ((n+d-6)+3*(j+1)+n) y z ry rz
      (by omega) (by omega) (SplitWindow.relax price (by omega)) bigB

theorem strongBelow68 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=10)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 10≤Fintype.card Q)
    (le : Fintype.card Q≤67) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤4355 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,small⟩:=OrbitWindow.first M hs a 10 (by decide) rank
  by_cases late : (Fintype.card Q-10)/2+1<v.length
  · obtain ⟨w,hw,wl⟩:=tenExtraLinear M hs reach a e c entry v bad earlier (by omega) late ge
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=OddPrices.tenTwo M hs ge [a] _ rank.le small
  simp only [List.length_append,List.length_cons,List.length_nil] at wl
  by_cases cheap : w.length≤4355
  · exact ⟨w,hw,cheap⟩
  exact tenMiddle67 M hs a reach e c ei onto entry v bad earlier (by omega)

theorem tenFrom67 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤10) (ge : 67≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  by_cases big : 68≤Fintype.card Q
  · exact tenFrom68 M hs a rank big
  have n : Fintype.card Q=67:=by omega
  rw [n]
  refine RankSplice.assemble M hs a 10 67 n rank
    (fun i=>if i≤67 then 4355 else cap 68 i) (fun i=>60*i) 4356 ?_ ?_ (by decide) (by decide) ?_ ?_ (by decide)
  · intro I _ _ D h r reach lower
    split
    · exact strongBelow68 D h a r reach lower (by assumption)
    · exact strongTen D h a r reach lower
  · intro I _ _ D h k m
    obtain ⟨w,hw,wl⟩:=OddPrices.nine D h m [a] k
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  · intro i lt lo
    rw [if_pos (by omega)]
  · intro i lt lo
    omega

#print axioms turnsTen
#print axioms tenMiddle67
#print axioms strongBelow68
#print axioms tenFrom67
end LongReturns.CrossTen
