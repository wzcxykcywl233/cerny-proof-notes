import NearWindow
import Middle
import OddCycle

/-! In a nontransitive return window a cross edge improves the last
pair, while the lack of such an edge improves the last triple. -/
namespace LongReturns.Window54
open Finset WeightedBallGrowth ChromaticFive SplitWindow OrbitWindow SaturatedRows
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem cut (M : DFA α Q) (e : I→Q) (c : Q→I)
    (k m : ℕ) (km : k≤ m)
    (perm : ∀ u : List α,u.length ≤ m → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c m) :
    ∃ U : Finset I,U.Nonempty ∧ Uᶜ.Nonempty ∧ U.card≤3 ∧
      Stable (action M e c k) (fun u => u.val.length≤k) U := by
  obtain ⟨U,pos,neg,st⟩ := OrbitWindow.partition M e c m k miss
  by_cases small : U.card≤3
  · exact ⟨U,pos,neg,small,fun i hi g gl => st _ hi g (gl.trans km)⟩
  refine ⟨Uᶜ,neg,by simpa using pos,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]
    omega
  intro i hi g gl
  apply mem_compl.mpr
  exact fun h => mem_compl.mp hi ((OrbitWindow.reflect M e c k k le_rfl
    (fun u hu => perm u (hu.trans km)) U (fun j hj b bl => st j hj b (bl.trans km)) g.val gl i).mp h)

omit [DecidableEq Q] in
private theorem crossing (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (chain : Two M e c k k)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty) (small : U.card≤3)
    (st : Stable (action M e c k) (fun u => u.val.length≤k) U)
    (B : ℕ) (p3 : PairIn M 3 (B+11*(k+1))) (hit : Cross M e B U) :
    PairIn M 2 (B+11*(k+1)+Fintype.card Q) := by
  have across := fill M a e c entry k perm chain U pos neg st B hit
  have ub : U.card*Uᶜ.card-1≤11 := by
    rw [card_compl,Fintype.card_fin]
    interval_cases hU : U.card <;> decide
  obtain ⟨X,sub,left,right⟩ := twoParts M e ei _ p3 U small
  exact pairSign M hs reach a e c onto entry _ U pos X sub left right
    (fun i hi j hj => inc (across i hi j hj) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ub) _))

omit [DecidableEq Q] in
private theorem silent (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (p4 : PairIn M 4 B) (no : ¬Cross M e B U) :
    PairIn M 3 (B+Fintype.card Q) := by
  rcases oneSide M e ei _ p4 U no with left|right
  · exact threeCost M hs reach a e c ei onto entry B p4 U pos left no
  apply threeCost M hs reach a e c ei onto entry B p4 Uᶜ neg right
  rintro ⟨x,hx,y,hy,h⟩
  exact no ⟨y,by simpa using hy,x,hx,Cheap.symm h⟩

omit [DecidableEq Q] in
private theorem noEdge (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 2≤Fintype.card Q)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q)) (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (B : ℕ) (p3 : PairIn M 3 B) (no : ¬Cross M e B U) :
    PairIn M 2 (B+Fintype.card Q) := by
  classical
  have right := otherSide M e ei B p3 U pos no
  have left : Clique M e B U := by
    have no' : ¬Cross M e B Uᶜ := by
      rintro ⟨x,hx,y,hy,h⟩
      exact no ⟨y,by simpa using hy,x,hx,Cheap.symm h⟩
    simpa using otherSide M e ei B p3 Uᶜ neg no'
  let col (i : I) : Fin 2 := if i∈U then 0 else 1
  have ok (i j : I) (h : col i=col j) : Cheap M B (e i) (e j) := by
    by_cases x : i∈U <;> by_cases y : j∈U
    · exact left _ x _ y
    · simp [col,x,y] at h
    · simp [col,x,y] at h
    · exact right _ (mem_compl.mpr x) _ (mem_compl.mpr y)
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col B ok
  exact relax two (by simp only [List.length_singleton];omega)

private theorem chain2 (M : DFA α Q)
    (hi : Fintype.card Q≤20) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (perm : ∀ u : List α,u.length≤6 → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c 6) : Two M e c 2 2 := by
  intro X Y nx xy py sx sy
  obtain ⟨x,hx⟩ := nx
  have hy := xy.1 hx
  have inf := SplitWindow.inherit M reach e c ei onto 2 6 (by decide)
    (by rw [Fintype.card_fin];omega) perm miss
  have xp : X≠univ := fun h => py (eq_univ_of_forall (fun j => xy.1 (h ▸ mem_univ j)))
  rcases (inf Y ⟨x,hy⟩ py (fun i h g => sy i h g g.property)).2.2
    X ⟨x,hx⟩ xp (fun i h g => sx i h g g.property) with h|h
  · exact xy.2 h.ge
  · exact mem_compl.mp (show x∈Yᶜ by rw [←h];exact hx) hy

private theorem payoff (M : DFA α Q)
    (v : List α) (small : (univ.image (fun q => M.evalFrom q v)).card≤5)
    (B C D E : ℕ) (p5 : PairIn M 5 B) (p4 : PairIn M 4 C)
    (p3 : PairIn M 3 D) (p2 : PairIn M 2 E) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤v.length+B+C+D+E := by
  obtain ⟨z,zl,hz⟩ := drop M 5 _ p5 _ small
  obtain ⟨r,rl,hr⟩ := drop M 4 _ p4 _ hz
  obtain ⟨s,sl,hh⟩ := drop M 3 _ p3 _ hr
  obtain ⟨p,pl,hp⟩ := drop M 2 _ p2 _ hh
  refine ⟨v++z++r++s++p,sync_of_one M
    (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hp),?_⟩
  simp only [List.length_append]
  omega

set_option maxHeartbeats 2200000 in
theorem sevenMid20 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (lo : 19≤Fintype.card Q) (hi : Fintype.card Q≤20)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 7 → Q) (c : Q → Fin 7) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (vlo : 6≤v.length) (vhi : v.length≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤Fintype.card Q+341 := by
  classical
  let s:=ret M e c v
  let h:=v++[a]
  have gate (i : Fin 7) : M.evalFrom (e i) h=e (s i):=by simp [h,s,ret,row,DFA.evalFrom_of_append,entry]
  have hl : h.length=v.length+1:=by simp [h]
  let u:=a::h
  let R:=univ.image s
  have low : R.card≤6:=by
    have up:=R.card_le_univ
    by_contra! fail
    have eq : R.card=(univ : Finset (Fin 7)).card:=by simp at up ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq : Set.InjOn s (univ : Finset (Fin 7))))
  have lands (q : Q) : ∃ i∈R,M.evalFrom q u=e i:=by
    exact ⟨s (c q),mem_image_of_mem _ (mem_univ _),by rw [show u=a::h from rfl,DFA.evalFrom_cons,entry,gate]⟩
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤6:=by
    have sub : univ.image (fun q => M.evalFrom q u)⊆R.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      obtain ⟨i,hi,eq⟩:=lands q
      exact mem_image.mpr ⟨_,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans low)
  have ra : (univ.image (fun q => M.evalFrom q [a])).card≤7:=by
    have sub : univ.image (fun q => M.evalFrom q [a])⊆univ.image e:=by
      intro p hp
      obtain ⟨q,_,rfl⟩:=mem_image.mp hp
      exact mem_image.mpr ⟨c q,mem_univ _, (entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have ul : u.length=v.length+2 := by simp [u,h]
  let m := v.length-1
  have ml : 5≤ m := by unfold m;omega
  have mh : m≤6 := by unfold m;omega
  have mp (t : List α) (ht : t.length≤ m) := earlier t (by unfold m at ht;omega)
  have p₅ (t : List α) (ht : t.length≤5) := mp t (by omega)
  by_cases tr : Trans M e c m
  · have ch := thirds M reach e c 5 m ml (by rw [Fintype.card_fin];omega) p₅
    have cheap := (turns M a e c entry (by decide) 5 m ml mp tr ch v bad).1
    rw [Fintype.card_fin] at cheap
    have one : Turn M e 6 21 := NearWindow.loosen cheap (by omega)
    obtain ⟨y,X,yl,xc,xs⟩ := continueAt M e 6 _ (by decide) one u R low lands
    have ry : (univ.image (fun q => M.evalFrom q y)).card≤5 := by
      have sub : univ.image (fun q => M.evalFrom q y)⊆X.image e:=by
        intro p hp
        obtain ⟨q,_,rfl⟩:=mem_image.mp hp
        obtain ⟨i,hi,eq⟩:=xs q
        exact mem_image.mpr ⟨_,hi,eq.symm⟩
      exact (card_le_card sub).trans (card_image_le.trans xc)
    have p5 := LowWord.localPrice M hs [a] 5 7 (by decide) (by decide) (by decide) e c entry onto _ one
    have p4 := LowWord.Reuse.reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) ra _ p5
    have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega) (by decide)
      (by decide) (by decide) ru _ p4
    have p2 := OddCycle.six M hs (by omega) u ru _ _ p3 p5
    obtain ⟨w,hw,wl⟩ := payoff M y ry _ _ _ _ p5 p4 p3 p2
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by omega⟩
  have p6 := LowWord.Reuse.start M hs u 6 (by decide) (by omega) ru
  have p5 := LowWord.Reuse.reuse M hs [a] 5 7 4 (by decide) (by omega) (by decide)
    (by decide) (by decide) ra _ p6
  have p4 := LowWord.Reuse.reuse M hs [a] 4 7 2 (by decide) (by omega) (by decide)
    (by decide) (by decide) ra _ p5
  have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega) (by decide)
    (by decide) (by decide) ru _ p4
  simp only [List.length_singleton] at p5 p4 p3
  obtain ⟨t,tl,rt⟩ := drop M 6 _ p6 _ ru
  have red : (univ.image (fun q => M.evalFrom q (u++t))).card≤5 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rt
  by_cases early : v.length=6
  · obtain ⟨U,pos,neg,small,st⟩ := cut M e c 5 m ml mp tr
    have ch := thirds M reach e c 5 5 le_rfl (by rw [Fintype.card_fin];omega) p₅
    by_cases hit : Cross M e 59 U
    · have p2 := crossing M hs reach a e c ei onto entry 5 p₅ ch U pos neg small st 59
        (relax p3 (by omega)) hit
      obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 p3 p2
      exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
    have triple := silent M hs reach a e c ei onto entry U pos neg 59 (relax p4 (by omega)) hit
    have p2 := OddCycle.six M hs (by omega) u ru _ _ triple p5
    obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 triple p2
    exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
  have eq : m=6 := by unfold m;omega
  obtain ⟨U,pos,neg,small,st⟩ := cut M e c 2 m (by omega) mp tr
  rw [eq] at mp tr
  have ch := chain2 M hi reach e c ei onto mp tr
  by_cases hit : Cross M e 80 U
  · have p2 := crossing M hs reach a e c ei onto entry 2 (fun w h=>p₅ w (by omega)) ch
      U pos neg small st 80 (relax p3 (by omega)) hit
    obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 p3 p2
    exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
  have no : ¬ Cross M e 60 U := by
    rintro ⟨x,hx,y,hy,h⟩
    exact hit ⟨x,hx,y,hy,inc h (by decide)⟩
  have triple' := silent M hs reach a e c ei onto entry U pos neg 60 (relax p4 (by omega)) no
  have p2 := noEdge M hs (by omega) a e c ei entry U pos neg 80 (relax triple' (by omega)) hit
  obtain ⟨w,hw,wl⟩ := payoff M _ red _ _ _ _ p5 p4 triple' p2
  exact ⟨w,hw,by rw [List.length_append] at wl;omega⟩
#print axioms sevenMid20
end LongReturns.Window54
