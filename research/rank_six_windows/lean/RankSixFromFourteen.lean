import FinalAll

/-!
# Square bound for any synchronizing automaton with a rank-at-most-six
letter and at least fourteen states. Includes transient states.
-/
namespace LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
/- A six-label palette derived from physical compression bounds. -/
namespace SixPalette
open Finset

abbrev I := Fin 6
def mate (a b i j : I) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (a b i j : I) : Decidable (mate a b i j) := by unfold mate;infer_instance
def two (a b c d i : I) := if i=b then a else if i=d then c else i

set_option maxHeartbeats 4000000 in
theorem two_ok (a b c d : I) (ab : a≠b) (ad : a≠d)
    (cb : c≠b) (cd : c≠d) (bd : b≠d) :
    (univ.image (two a b c d)).card=4 ∧
    ∀ i j,two a b c d i=two a b c d j →
      i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  revert a b c d
  set_option maxRecDepth 100000 in decide



open ChromaticFive
variable {α Q : Type*}
set_option maxHeartbeats 4000000 in
private theorem pack (M : DFA α Q) (e : Fin 6 → Q) (p : Fin 6 → Fin 6) (k B : ℕ)
    (size : (univ.image p).card=k)
    (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    ∃ c : Fin 6 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let P := univ.image p
  let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
  let pick (i : Fin 6) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
  intro y
  obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
  have eq : pick i=ix.symm y := Subtype.ext hi
  exact ⟨i,by simp [eq]⟩

set_option maxHeartbeats 4000000 in
private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 6 → Q} {a b i j : Fin 6}
    (edge : Cheap M B (e a) (e b)) (matchEdge : SixPalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

set_option maxHeartbeats 4000000 in
private theorem twoColors (M : DFA α Q) (e : Fin 6 → Q) (B : ℕ) (a b c d : Fin 6)
    (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
    (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
    (together : a=c → Cheap M B (e b) (e d)) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨card,classes⟩ := SixPalette.two_ok a b c d ab ad cb cd bd
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|p|p|⟨same,p⟩
  · exact Cheap.refl _ _ _
  · exact flip first p
  · exact flip second p
  · exact flip (together same) p

set_option maxHeartbeats 4000000 in
theorem surjFour (M : DFA α Q) (e : Fin 6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ col : Fin 6 → Fin 4,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  have away (x : Fin 6) : ∃ a b : Fin 6,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
    obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
      Fin.succAbove_ne x j,edge⟩
  obtain ⟨a,b,ab,_,_,first⟩ := away 0
  obtain ⟨c,d,cd,ca,da,second⟩ := away a
  by_cases sep : c≠b ∧ d≠b
  · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
  have join (a b c d : Fin 6) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
      (edge : Cheap M B (e c) (e d)) : ∃ u,u≠a ∧ u≠b ∧ Cheap M B (e b) (e u) := by
    by_cases eq : c=b
    · subst c;exact ⟨d,da,cd.symm,edge⟩
    · have v : d=b := by by_contra h;exact no ⟨eq,h⟩
      subst d;exact ⟨c,ca,eq,edge.symm⟩
  obtain ⟨u,ua,ub,bu⟩ := join a b c d cd ca da sep second
  obtain ⟨s,t,st,sb,tb,third⟩ := away b
  by_cases sep2 : s≠a ∧ t≠a
  · exact twoColors M e B a b s t ab sep2.2.symm sb st tb.symm first third (fun eq => (sep2.1 eq.symm).elim)
  obtain ⟨v,vb,va,av⟩ := join b a s t st sb tb sep2 third
  by_cases uv : u=v
  · subst v
    exact twoColors M e B a b a u ab ua.symm ab ua.symm ub.symm first av (fun _ => bu)
  · exact twoColors M e B b u a v ub.symm vb.symm ua.symm va.symm uv bu av (fun eq => (ab eq.symm).elim)

set_option maxHeartbeats 4000000 in
theorem colorFour (M : DFA α Q) (e : Fin 6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ col : Fin 6 → Fin 4,∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨c,_,hc⟩ := surjFour M e ei B hit
  exact ⟨c,hc⟩
end SixPalette

/- Cost of a rank-six letter with independent four-point and five-point entries. -/
namespace SixPrice
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩

theorem costs (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    PairIn M 5 (t.length+Fintype.card Q-4) ∧ PairIn M 4 (t.length+2*Fintype.card Q-6) ∧
    PairIn M 3 (2*t.length+3*Fintype.card Q-8) := by
  classical
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨e,ei,c,ec⟩ := label M [a] 6 hn rank.le
  obtain ⟨f,fi,d,fd⟩ := label M t 5 (by omega) r5
  have five : PairIn M 5 (t.length+Fintype.card Q-4) := by
    convert ChromaticFourTail.step M hs (k:=5) (by decide) f t d fd id 0
      (fun i j h => by change i=j at h;subst j;exact Cheap.refl _ _ _) using 1
    omega
  obtain ⟨p,cp⟩ := SixPalette.colorFour M e ei _ five
  have four : PairIn M 4 (t.length+2*Fintype.card Q-6) := by
    convert ChromaticFourTail.step M hs (k:=4) (by decide) e [a] c ec p _ cp using 1
    simp only [List.length_singleton];omega
  obtain ⟨q,_,cq⟩ := ChromaticFive.colorThree M f fi _ four
  refine ⟨five,four,?_⟩
  convert ChromaticFourTail.step M hs (k:=3) (by decide) f t d fd q _ cq using 1
  omega

theorem finish (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 4≤Fintype.card Q)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4)
    (B C : ℕ) (four : PairIn M 4 B) (three : PairIn M 3 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+B+2*C+Fintype.card Q-1 := by
  classical
  obtain ⟨f,_,g,ent4⟩ := label M z 4 hn r4
  obtain ⟨q,cq⟩ := FourPhysical.color M three f
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) f z g ent4 q _ cq
  obtain ⟨u,ul,hu⟩ := drop M 4 _ four _ r4
  obtain ⟨x,xl,hx⟩ := drop M 3 _ three _ hu
  obtain ⟨y,yl,hy⟩ := drop M 2 _ two _ hx
  refine ⟨z++u++x++y,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hy),?_⟩
  simp only [List.length_append]
  omega

theorem mixed (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+5*t.length+9*Fintype.card Q-23 := by
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨_,four,three⟩ := costs M hs a rank t r5
  obtain ⟨w,hw,b⟩ := finish M hs (by omega) z r4 _ _ four three
  exact ⟨w,hw,by omega⟩

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (t : List α) (r5 : (univ.image (fun q => M.evalFrom q t)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤9*t.length+11*Fintype.card Q-31 := by
  have hn : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  obtain ⟨five,_,_⟩ := costs M hs a rank t r5
  obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
  have r4 : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu
  obtain ⟨w,hw,b⟩ := mixed M hs a rank t r5 (t++u) r4
  exact ⟨w,hw,by rw [List.length_append] at b;omega⟩

end SixPrice

/- Hard-triangle coloring of the six-point return graph. -/
namespace SixPalette
open ChromaticFive Finset
abbrev I3 := Fin 3
abbrev I6 := Fin 6

set_option maxHeartbeats 4000000 in
private theorem assign (R : I3 → I3 → Prop) (A B C : Prop)
    (row : ∀ i,R i 0 ∨ R i 1 ∨ R i 2)
    (column : ∀ j,R 0 j ∨ R 1 j ∨ R 2 j)
    (pair : ∀ i j,i<j → ∀ l m : I3,l≠m →
      R i l ∨ R i m ∨ R j l ∨ R j m ∨ (if i=0 then if j=1 then A else B else C)) :
    ∃ x y z : I3,R 0 x ∧ R 1 y ∧ R 2 z ∧ (x=y → A) ∧ (x=z → B) ∧ (y=z → C) := by
  by_contra bad
  have miss (x y z : I3) := fun (h : R 0 x ∧ R 1 y ∧ R 2 z ∧ (x=y → A) ∧ (x=z → B) ∧ (y=z → C)) =>
    bad ⟨x,y,z,h⟩
  have r0 := row 0
  have c0 := column 0
  have r1 := row 1
  have c1 := column 1
  have r2 := row 2
  have c2 := column 2
  have p0101 := pair 0 1 (by decide) 0 1 (by decide)
  have p0102 := pair 0 1 (by decide) 0 2 (by decide)
  have p0112 := pair 0 1 (by decide) 1 2 (by decide)
  have p0201 := pair 0 2 (by decide) 0 1 (by decide)
  have p0202 := pair 0 2 (by decide) 0 2 (by decide)
  have p0212 := pair 0 2 (by decide) 1 2 (by decide)
  have p1201 := pair 1 2 (by decide) 0 1 (by decide)
  have p1202 := pair 1 2 (by decide) 0 2 (by decide)
  have p1212 := pair 1 2 (by decide) 1 2 (by decide)
  have m000 := miss 0 0 0
  have m001 := miss 0 0 1
  have m002 := miss 0 0 2
  have m010 := miss 0 1 0
  have m011 := miss 0 1 1
  have m012 := miss 0 1 2
  have m020 := miss 0 2 0
  have m021 := miss 0 2 1
  have m022 := miss 0 2 2
  have m100 := miss 1 0 0
  have m101 := miss 1 0 1
  have m102 := miss 1 0 2
  have m110 := miss 1 1 0
  have m111 := miss 1 1 1
  have m112 := miss 1 1 2
  have m120 := miss 1 2 0
  have m121 := miss 1 2 1
  have m122 := miss 1 2 2
  have m200 := miss 2 0 0
  have m201 := miss 2 0 1
  have m202 := miss 2 0 2
  have m210 := miss 2 1 0
  have m211 := miss 2 1 1
  have m212 := miss 2 1 2
  have m220 := miss 2 2 0
  have m221 := miss 2 2 1
  have m222 := miss 2 2 2
  clear row column pair miss bad
  simp only [show (0:I3) ≠ 1 by decide,show (0:I3) ≠ 2 by decide,show (1:I3) ≠ 2 by decide,
    show (1:I3) ≠ 0 by decide,show (2:I3) ≠ 0 by decide,show (2:I3) ≠ 1 by decide,
    ite_true,ite_false,true_implies,false_implies,and_true,true_and] at *
  grind (splits := 60) only

open ChromaticFive Finset

set_option maxHeartbeats 4000000 in
private theorem complete {m n : ℕ} (sum : m+n=6) (f : Fin m → I6) (fi : Function.Injective f) :
    ∃ g : Fin n → I6, ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i := by
  classical
  let T := (univ.image f)ᶜ
  have sz : T.card=n := by
    simp [T,card_compl,card_image_of_injective _ fi,I6]
    omega
  let a : T ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  refine ⟨fun j => (a.symm j).val,?_⟩
  intro i
  by_cases h : i ∈ univ.image f
  · obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact Or.inl ⟨j,eq⟩
  · exact Or.inr ⟨a ⟨i,mem_compl.mpr h⟩,by simp⟩

set_option maxHeartbeats 4000000 in
private theorem paste {m n : ℕ} (f : Fin m → I6) (g : Fin n → I6)
    (all : ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i)
    (R : I6 → I6 → Prop) (sym : ∀ {x y},R x y → R y x)
    (p : Fin m → I3) (q : Fin n → I3)
    (l : ∀ i j,p i=p j → R (f i) (f j))
    (r : ∀ i j,q i=q j → R (g i) (g j))
    (both : ∀ i j,q i=p j → R (g i) (f j)) :
    ∃ c : I6 → I3,∀ i j,c i=c j → R i j := by
  classical
  have paint (i : I6) : ∃ k,(∃ j,f j=i ∧ p j=k) ∨ ∃ j,g j=i ∧ q j=k := by
    rcases all i with ⟨j,e⟩|⟨j,e⟩
    · exact ⟨_,Or.inl ⟨j,e,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨j,e,rfl⟩⟩
  choose c col using paint
  refine ⟨c,?_⟩
  intro i j eq
  rcases col i with ⟨x,rfl,hx⟩|⟨x,rfl,hx⟩ <;> rcases col j with ⟨y,rfl,hy⟩|⟨y,rfl,hy⟩
  · exact l x y (hx.trans (eq.trans hy.symm))
  · exact sym (both y x (hy.trans (eq.symm.trans hx.symm)))
  · exact both x y (hx.trans (eq.trans hy.symm))
  · exact r x y (hx.trans (eq.trans hy.symm))

set_option maxHeartbeats 4000000 in
private theorem triples (R : I6 → I6 → Prop) (refl : ∀ i,R i i) (sym : ∀ {x y},R x y → R y x)
    (quad : ∀ i j k l,R i j ∨ R i k ∨ R i l ∨ R j k ∨ R j l ∨ R k l)
    (alive : ∀ x,∃ y,x≠y ∧ R x y)
    (f g : I3 → I6) (all : ∀ i,(∃ j,f j=i) ∨ ∃ j,g j=i)
    (hard : ∀ i j,R (f i) (f j) → i=j) :
    ∃ c : I6 → I3,∀ i j,c i=c j → R i j := by
  obtain ⟨x,y,z,rx,ry,rz,xy,xz,yz⟩ :=
    assign (fun i j => R (g i) (f j)) (R (g 0) (g 1)) (R (g 0) (g 2)) (R (g 1) (g 2))
      (by
        intro i
        rcases quad (g i) (f 0) (f 1) (f 2) with h|h|h|h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact ((by decide : (0:I3)≠1) (hard _ _ h)).elim
        · exact ((by decide : (0:I3)≠2) (hard _ _ h)).elim
        · exact ((by decide : (1:I3)≠2) (hard _ _ h)).elim)
      (by
        intro j
        obtain ⟨v,ne,r⟩ := alive (f j)
        rcases all v with ⟨k,rfl⟩|⟨k,rfl⟩
        · exact (ne (congrArg f (hard _ _ r))).elim
        · fin_cases k
          · exact .inl (sym r)
          · exact .inr (.inl (sym r))
          · exact .inr (.inr (sym r)))
      (by
        intro i j lt l m ne
        rcases quad (g i) (g j) (f l) (f m) with h|h|h|h|h|h
        · apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr
          fin_cases i <;> fin_cases j <;> first | exact h | contradiction
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact (ne (hard _ _ h)).elim)
  apply paste f g all R sym id ![x,y,z]
  · intro i j he
    change i=j at he
    subst j
    exact refl _
  · intro i j he
    fin_cases i <;> fin_cases j <;> first | exact refl _ | exact xy he | exact xz he | exact yz he | exact sym (xy he.symm) | exact sym (xz he.symm) | exact sym (yz he.symm)
  · intro i j he
    change ![x,y,z] i=j at he
    subst j
    fin_cases i
    · exact rx
    · exact ry
    · exact rz


set_option maxHeartbeats 4000000 in
private theorem noTriangle (R : I6 → I6 → Prop) (refl : ∀ i,R i i) (sym : ∀ {x y},R x y → R y x)
    (g : Fin 4 → I6) (simple : ∀ a b c,R a b ∨ R a c ∨ R b c) :
    ∃ p : Fin 4 → Fin 2,∀ i j,p i=p j → R (g i) (g j) := by
  classical
  let bit (i j : Fin 4) := decide (R (g i) (g j))
  let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
  have s (i j : Fin 4) : R (g i) (g j) ↔ R (g j) (g i) := ⟨sym,sym⟩
  have eqv (i j : Fin 4) : FourPalette.edge b i j=true ↔ R (g i) (g j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (refl _)
            | simpa [FourPalette.edge,b,bit] using s _ _
  have ok : FourPalette.noTri b := by
    intro i j k
    simpa only [eqv] using simple (g i) (g j) (g k)
  obtain ⟨p,hp⟩ := FourPalette.paint b ok
  exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

set_option maxHeartbeats 4000000 in
theorem colorThree {α Q : Type*} (M : DFA α Q) (e : I6 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 4 B)
    (alive : ∀ x : I6,∃ y : I6,x≠y ∧ Cheap M B (e x) (e y)) :
    ∃ c : I6 → I3,∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let R (x y : I6) := Cheap M B (e x) (e y)
  have refl (x : I6) : R x x := Cheap.refl _ _ _
  have sym {x y : I6} (h : R x y) : R y x := Cheap.symm h
  have quad (a b c d : I6) : R a b ∨ R a c ∨ R a d ∨ R b c ∨ R b d ∨ R c d := by
    let t : Fin 4 → I6 := ![a,b,c,d]
    have yes : ∃ i j,i≠j ∧ R (t i) (t j) := by
      by_cases inj : Function.Injective t
      · exact hit _ (ei.comp inj)
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i,j,eq,ne⟩ := inj
        exact ⟨i,j,ne,by rw [eq];exact refl _⟩
    obtain ⟨i,j,ne,h⟩ := yes
    by_contra! bad
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := bad
    fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact ab h | exact ac h | exact ad h | exact bc h | exact bd h | exact cd h | exact ab (sym h) | exact ac (sym h) | exact ad (sym h) | exact bc (sym h) | exact bd (sym h) | exact cd (sym h)
  by_cases h : ∃ f : I3 → I6,∀ i j,R (f i) (f j) → i=j
  · obtain ⟨f,fr⟩ := h
    obtain ⟨g,all⟩ := complete (n:=3) (by decide) f (fun i j eq => fr i j (by rw [eq];exact refl _))
    exact triples R refl sym quad alive f g all fr
  have simple (a b c : I6) : R a b ∨ R a c ∨ R b c := by
    by_contra! bad
    obtain ⟨ab,ac,bc⟩ := bad
    apply h
    refine ⟨![a,b,c],?_⟩
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim | exact (ab (sym eq)).elim | exact (ac (sym eq)).elim | exact (bc (sym eq)).elim
  obtain ⟨y,ne,ok⟩ := alive 0
  let f : Fin 2 → I6 := ![0,y]
  have fi : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  obtain ⟨g,all⟩ := complete (n:=4) (by decide) f fi
  obtain ⟨q,rq⟩ := noTriangle R refl sym g simple
  apply paste f g all R sym (fun _ => 0) (fun i => (q i).succ)
  · intro i j _
    fin_cases i <;> fin_cases j <;> first | exact refl _ | exact ok | exact sym ok
  · exact fun i j h => rq i j (Fin.succ_injective _ h)
  · exact fun i j h => ((q i).succ_ne_zero h).elim

end SixPalette

/- Four-letter middle words returning to a six-point image in fourteen states. -/
namespace Window14
open Finset ChromaticFive PoolRows TwoPoolPartition
abbrev J := Fin 6
variable {α Q : Type*}

/-- A missing incident edge after three rounds forces a proper stable support. -/
theorem support (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
    (five : PairIn M 5 16)
    (dead : ¬∀ x : J,∃ y : J,x≠y ∧ Cheap M 28 (e x) (e y)) :
    ∃ S : Finset J,3≤S.card ∧ S≠univ ∧ Invar M e c 3 S ∧
      ∀ x y,x≠y → Cheap M 16 (e x) (e y) → x∈S := by
  classical
  let U (k : ℕ) := univ.filter fun x : J => ∃ y : J,x≠y ∧ Cheap M k (e x) (e y)
  have mem (k x) : x∈U k ↔ ∃ y : J,x≠y ∧ Cheap M k (e x) (e y) := by simp [U]
  have mono : Monotone U := by
    intro k l le i hi
    obtain ⟨j,ne,w,wl,h⟩ := (mem k i).mp hi
    exact (mem l i).mpr ⟨j,ne,w,wl.trans le,h⟩
  have two (x : J) : 2≤((U 16).erase x).card := by
    obtain ⟨i,j,ne,ed⟩ := five (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    have ij : x.succAbove i ≠ x.succAbove j := fun h => ne (Fin.succAbove_right_injective h)
    have sub : {x.succAbove i,x.succAbove j} ⊆ (U 16).erase x := by
      refine insert_subset_iff.mpr ⟨mem_erase.mpr ⟨Fin.succAbove_ne x i,?_⟩,singleton_subset_iff.mpr ?_⟩
      · exact (mem _ _).mpr ⟨_,ij,ed⟩
      · exact mem_erase.mpr ⟨Fin.succAbove_ne x j,(mem _ _).mpr ⟨_,ij.symm,ed.symm⟩⟩
    exact (card_pair ij) ▸ card_le_card sub
  have start : 3≤(U 16).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(U 16).card from lt_of_lt_of_le (by decide : 0<2)
      ((two 0).trans (card_le_card (erase_subset _ _))))
    have b := two x
    rw [card_erase_of_mem hx] at b
    omega
  have top : (U 28).card<6 := by
    have ne : U 28≠univ := fun h => dead (fun i => (mem _ _).mp (h ▸ mem_univ i))
    simpa [J] using card_lt_card (ssubset_of_subset_of_ne (subset_univ _) ne)
  have eq : ∃ k,16≤k ∧ k+4≤28 ∧ U k=U (k+4) := by
    by_contra! bad
    have step (k : ℕ) (lo : 16≤k) (hi : k+4≤28) : (U k).card < (U (k+4)).card :=
      card_lt_card (ssubset_of_subset_of_ne (mono (by omega)) (bad k lo hi))
    have b := step 16 (by decide) (by decide)
    have c' := step 20 (by decide) (by decide)
    have d := step 24 (by decide) (by decide)
    norm_num at b c' d
    omega
  obtain ⟨k,lo,hi,eq⟩ := eq
  have proper : U k≠univ := by
    have u := card_le_card (mono (show k≤28 by omega))
    intro h
    rw [h,card_univ,Fintype.card_fin] at u
    omega
  refine ⟨U k,start.trans (card_le_card (mono lo)),proper,?_,fun x y ne edge =>
    mono lo ((mem _ _).mpr ⟨y,ne,edge⟩)⟩
  intro v vl
  let r := row M e c v
  have inj : Function.Injective r := good v vl
  have back (i : J) (h : r i∈U k) : i∈U k := by
    obtain ⟨y,ne,w,wl,hw⟩ := (mem _ _).mp h
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj y
    have applyRow (b : J) : M.evalFrom (e b) (v++[a])=e (r b) := by
      simp [r,row,DFA.evalFrom_of_append,entry]
    rw [eq]
    refine (mem _ _).mpr ⟨j,fun same => ne (congrArg r same),(v++[a])++w,by simp;omega,?_⟩
    rw [DFA.evalFrom_of_append,applyRow,DFA.evalFrom_of_append,applyRow]
    exact hw
  have sub : U k⊆(U k).image r := by
    intro i h
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact mem_image.mpr ⟨j,back _ h,rfl⟩
  have same : U k=(U k).image r := eq_of_subset_of_card_le sub card_image_le
  exact fun i => ⟨back i,fun h => same.symm ▸ mem_image_of_mem r h⟩

end Window14

/- A two-step exit from a prescribed pair inside a proper stable block. -/
namespace Window14
open Finset PoolRows TwoPoolPartition
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

theorem eject (M : DFA α Q) (a : α) (e : Fin 6 → Q) (c : Q → Fin 6)
    (n : Fintype.card Q=14) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (ei : Function.Injective e) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v))
    (S X : Finset (Fin 6)) (large : 3≤S.card) (proper : S≠univ) (stable : Invar M e c 3 S)
    (pair : X.card=2) (inside : X⊆S) (h : Fin 6) (hh : h∈X) :
    ∃ p : Equiv.Perm (Fin 6),Row M e p 7 ∧ p h∉X := by
  classical
  have upper : (pool c S).card≤S.card+5 := by
    have nn : Sᶜ.Nonempty := by
      by_contra! empty
      apply proper;simpa using congrArg (fun t : Finset (Fin 6) => tᶜ) empty
    have np : Sᶜ≠univ := by
      intro eq
      exact (mem_compl.mp (show h∈Sᶜ from eq ▸ mem_univ _)) (inside hh)
    have step := grow M reach e c ei onto Sᶜ nn np 3 (by intro v vl i;simp [stable v vl i])
    have diff : pool c Sᶜ=(pool c S)ᶜ := by ext x;simp [pool]
    rw [diff,card_compl,card_compl,Fintype.card_fin] at step
    omega
  have reflect (T : Finset (Fin 6)) (k : ℕ) (kle : k≤3)
      (fwd : ∀ v : List α,v.length≤k → ∀ i∈T,row M e c v i∈T) : Invar M e c k T := by
    intro v vl i
    have inj := good v (vl.trans kle)
    have sub : T.image (row M e c v) ⊆ T := image_subset_iff.mpr (fwd v vl)
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj])
    refine ⟨fun hv => ?_,fwd v vl i⟩
    rw [←eq] at hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hv
    exact inj he ▸ hj
  by_contra! no
  have kept (v : List α) (vl : v.length≤3) : row M e c v h∈X := by
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v vl))
    exact no p (PhysicalCut.castRow M e c [a] entry v 6 (by omega))
  have force (k l : ℕ) (kl : k+l=5) (kle : k≤3) (lle : l≤3)
      (move : ¬Invar M e c k {h}) : Invar M e c l X := by
    have someMove : ∃ v : List α,v.length≤k ∧ row M e c v h≠h := by
      by_contra! fix
      exact move (reflect _ k kle (fun v vl i hi => by rw [mem_singleton.mp hi,fix v vl];simp))
    obtain ⟨u,ul,diff⟩ := someMove
    have shape : X={h,row M e c u h} := by
      have sub : {h,row M e c u h}⊆X := insert_subset_iff.mpr ⟨hh,singleton_subset_iff.mpr (kept u (ul.trans kle))⟩
      exact (eq_of_subset_of_card_le sub (by rw [pair,card_pair diff.symm])).symm
    apply reflect _ l lle
    intro v vl i hi
    have cases' : i=h ∨ i=row M e c u h := by simpa [shape] using hi
    rcases cases' with rfl|rfl
    · exact kept v (vl.trans lle)
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good u (ul.trans kle)))
    let q := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (good v (vl.trans lle)))
    apply no (p.trans q)
    have hcost := PoolRows.comp (PhysicalCut.castRow M e c [a] entry u k ul)
      (PhysicalCut.castRow M e c [a] entry v l vl)
    rw [show k+[a].length+(l+[a].length)=7 by simp;omega] at hcost
    exact hcost
  have inc : X⊂S := ssubset_of_subset_of_ne inside (by intro eq;rw [eq] at pair;omega)
  have one : {h}⊂X := ssubset_of_subset_of_ne (singleton_subset_iff.mpr hh)
    (by intro eq;rw [←eq,card_singleton] at pair;omega)
  have nx : ¬Invar M e c 3 X := fun st =>
    no_split M reach e c ei onto 3 3 le_rfl S X ⟨h,hh⟩ inc proper stable st (by omega)
  have nh : ¬Invar M e c 3 {h} := fun st =>
    no_split M reach e c ei onto 3 3 le_rfl S {h} (singleton_nonempty h) (lt_trans one inc) proper stable st (by omega)
  have sx : Invar M e c 2 X := force 3 2 rfl (by decide) (by decide) nh
  have sh : Invar M e c 2 {h} := by by_contra neg;exact nx (force 2 3 rfl (by decide) (by decide) neg)
  have px : X≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at pair;omega
  have lower : X.card+2+2 ≤ (pool c X).card := by
    by_contra! bad
    exact no_split M reach e c ei onto 2 2 le_rfl X {h} (singleton_nonempty h) one px sx sh bad
  have non : (S\X).Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inside).mp inc))
  have other : S\X≠univ := fun eq =>
    (mem_sdiff.mp (show h∈S\X from eq ▸ mem_univ _)).2 hh
  have bound := grow M reach e c ei onto (S\X) non other 2 (by
    intro v vl i
    simp only [mem_sdiff,stable v (by omega) i,sx v vl i])
  have part : pool c (S\X)=pool c S\pool c X := by ext x;simp [pool]
  have sub : pool c X ⊆ pool c S := by
    intro i hi;exact mem_filter.mpr ⟨mem_univ _,inside (mem_filter.mp hi).2⟩
  rw [part,card_sdiff_of_subset sub,card_sdiff_of_subset inside] at bound
  omega
end Window14



/- Exact square budget through the fourth middle layer at fourteen states. -/
namespace Window14
open Finset ChromaticFive PoolRows TwoPoolPartition DefectRow
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem narrow (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤5 := by
  classical
  let s := row M e c v
  have card : (univ.image s).card≤5 := by
    have le := card_image_le (s:=univ) (f:=s)
    have ne : (univ.image s).card ≠ (univ : Finset J).card := by
      intro eq;exact bad (by simpa [s,Set.injOn_univ] using card_image_iff.mp eq)
    simp [J] at le ne
    omega
  have sub : (univ.image (fun q => M.evalFrom q (a::(v++[a]))))⊆(univ.image s).image e := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨s (c x),mem_image_of_mem _ (mem_univ _),?_⟩
    simp [s,row,DFA.evalFrom_of_append,entry]
  exact (card_le_card sub).trans (card_image_le.trans card)

theorem bound (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : J → Q) (c : Q → J) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤4) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
  classical
  by_cases good : ∀ u : List α,u.length≤3 → Function.Injective (row M e c u)
  swap
  · push Not at good
    obtain ⟨u,ul,fail⟩ := good
    obtain ⟨w,hw,b⟩ := SixPrice.reset M hs a rank _ (narrow M a e c entry u fail)
    simp only [List.length_cons,List.length_nil,List.length_append] at b
    exact ⟨w,hw,by omega⟩
  let t := a::(v++[a])
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := narrow M a e c entry v bad
  have tl : t.length=6 := by
    have t4 : ¬v.length≤3 := fun h => bad (good v h)
    simp [t];omega
  have end4 (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4)
      (zl : z.length≤18) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
    obtain ⟨w,hw,b⟩ := SixPrice.mixed M hs a rank t r5 z r4
    exact ⟨w,hw,by omega⟩
  obtain ⟨five,four,_⟩ := SixPrice.costs M hs a rank t r5
  rw [tl,n] at five four
  change PairIn M 5 16 at five
  change PairIn M 4 28 at four
  by_cases alive : ∀ x : J,∃ y : J,x≠y ∧ Cheap M 28 (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three : PairIn M 3 41 := by
      convert ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp using 1
      simp [n]
    obtain ⟨u,ul,ru⟩ := drop M 5 _ five _ r5
    have rz : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
      simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
    obtain ⟨w,hw,b⟩ := SixPrice.finish M hs (by omega) (t++u) rz _ _ four three
    exact ⟨w,hw,by rw [List.length_append] at b;omega⟩
  let s := row M e c v
  have sr : Row M e s 5 := PhysicalCut.castRow M e c [a] entry v 4 vl
  rcases GateBlockGeometry.classify s bad with low|proofG
  · obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry s 5 sr
    simp [J] at low
    exact end4 z (by omega) (by simp at zl;omega)
  let G := Classical.choice proofG
  obtain ⟨O,large,proper,stable,contains⟩ := support M a e c ei entry good five alive
  have inc : G.ker⊆O := by
    intro i hi
    have pos : 0<(G.ker.erase i).card := by rw [card_erase_of_mem hi,G.size];decide
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    obtain ⟨w,wl,act⟩ := sr
    exact contains i j ne.symm ⟨w,by omega,by rw [act,act,G.same i hi j mem]⟩
  have escape : ∃ p : Equiv.Perm J,Row M e p 7 ∧ p G.missed∉G.ker := by
    by_cases hm : G.missed∈G.ker
    · exact eject M a e c n reach ei onto entry good O G.ker large proper stable G.size inc G.missed hm
    · exact ⟨1,⟨[],by simp,fun _ => rfl⟩,hm⟩
  obtain ⟨p,pr,out⟩ := escape
  have sm := DefectRow.avoid s s G G p out
  obtain ⟨z,rz,zl⟩ := BoundaryOutput.enter M e c [a] entry _ _ (PoolRows.comp (PoolRows.comp sr pr) sr)
  simp only [J,Fintype.card_fin] at sm
  change (univ.image (fun q => M.evalFrom q z)).card ≤ (univ.image (s ∘ p ∘ s)).card at rz
  exact end4 z (by omega) (by simpa using zl)
end Window14

namespace SixOdd
set_option maxHeartbeats 8000000 in
theorem full (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Prop)
    (h0 : q0 ∨ q1 ∨ q5)
    (h1 : q0 ∨ q2 ∨ q6)
    (h2 : q0 ∨ q3 ∨ q7)
    (h3 : q0 ∨ q4 ∨ q8)
    (h4 : q1 ∨ q2 ∨ q9)
    (h5 : q1 ∨ q3 ∨ q10)
    (h6 : q1 ∨ q4 ∨ q11)
    (h7 : q2 ∨ q3 ∨ q12)
    (h8 : q2 ∨ q4 ∨ q13)
    (h9 : q3 ∨ q4 ∨ q14)
    (h10 : q5 ∨ q6 ∨ q9)
    (h11 : q5 ∨ q7 ∨ q10)
    (h12 : q5 ∨ q8 ∨ q11)
    (h13 : q6 ∨ q7 ∨ q12)
    (h14 : q6 ∨ q8 ∨ q13)
    (h15 : q7 ∨ q8 ∨ q14)
    (h16 : q9 ∨ q10 ∨ q12)
    (h17 : q9 ∨ q11 ∨ q13)
    (h18 : q10 ∨ q11 ∨ q14)
    (h19 : q12 ∨ q13 ∨ q14)
    (h20 : q0 ∨ q5 ∨ q9 ∨ q12 ∨ q3)
    (h21 : q0 ∨ q5 ∨ q10 ∨ q12 ∨ q2)
    (h22 : q0 ∨ q6 ∨ q9 ∨ q10 ∨ q3)
    (h23 : q0 ∨ q6 ∨ q12 ∨ q10 ∨ q1)
    (h24 : q0 ∨ q7 ∨ q10 ∨ q9 ∨ q2)
    (h25 : q0 ∨ q7 ∨ q12 ∨ q9 ∨ q1)
    (h26 : q1 ∨ q5 ∨ q6 ∨ q12 ∨ q3)
    (h27 : q1 ∨ q5 ∨ q7 ∨ q12 ∨ q2)
    (h28 : q1 ∨ q9 ∨ q6 ∨ q7 ∨ q3)
    (h29 : q1 ∨ q10 ∨ q7 ∨ q6 ∨ q2)
    (h30 : q2 ∨ q6 ∨ q5 ∨ q10 ∨ q3)
    (h31 : q2 ∨ q9 ∨ q5 ∨ q7 ∨ q3)
    (h32 : q0 ∨ q5 ∨ q9 ∨ q13 ∨ q4)
    (h33 : q0 ∨ q5 ∨ q11 ∨ q13 ∨ q2)
    (h34 : q0 ∨ q6 ∨ q9 ∨ q11 ∨ q4)
    (h35 : q0 ∨ q6 ∨ q13 ∨ q11 ∨ q1)
    (h36 : q0 ∨ q8 ∨ q11 ∨ q9 ∨ q2)
    (h37 : q0 ∨ q8 ∨ q13 ∨ q9 ∨ q1)
    (h38 : q1 ∨ q5 ∨ q6 ∨ q13 ∨ q4)
    (h39 : q1 ∨ q5 ∨ q8 ∨ q13 ∨ q2)
    (h40 : q1 ∨ q9 ∨ q6 ∨ q8 ∨ q4)
    (h41 : q1 ∨ q11 ∨ q8 ∨ q6 ∨ q2)
    (h42 : q2 ∨ q6 ∨ q5 ∨ q11 ∨ q4)
    (h43 : q2 ∨ q9 ∨ q5 ∨ q8 ∨ q4)
    (h44 : q0 ∨ q5 ∨ q10 ∨ q14 ∨ q4)
    (h45 : q0 ∨ q5 ∨ q11 ∨ q14 ∨ q3)
    (h46 : q0 ∨ q7 ∨ q10 ∨ q11 ∨ q4)
    (h47 : q0 ∨ q7 ∨ q14 ∨ q11 ∨ q1)
    (h48 : q0 ∨ q8 ∨ q11 ∨ q10 ∨ q3)
    (h49 : q0 ∨ q8 ∨ q14 ∨ q10 ∨ q1)
    (h50 : q1 ∨ q5 ∨ q7 ∨ q14 ∨ q4)
    (h51 : q1 ∨ q5 ∨ q8 ∨ q14 ∨ q3)
    (h52 : q1 ∨ q10 ∨ q7 ∨ q8 ∨ q4)
    (h53 : q1 ∨ q11 ∨ q8 ∨ q7 ∨ q3)
    (h54 : q3 ∨ q7 ∨ q5 ∨ q11 ∨ q4)
    (h55 : q3 ∨ q10 ∨ q5 ∨ q8 ∨ q4)
    (h56 : q0 ∨ q6 ∨ q12 ∨ q14 ∨ q4)
    (h57 : q0 ∨ q6 ∨ q13 ∨ q14 ∨ q3)
    (h58 : q0 ∨ q7 ∨ q12 ∨ q13 ∨ q4)
    (h59 : q0 ∨ q7 ∨ q14 ∨ q13 ∨ q2)
    (h60 : q0 ∨ q8 ∨ q13 ∨ q12 ∨ q3)
    (h61 : q0 ∨ q8 ∨ q14 ∨ q12 ∨ q2)
    (h62 : q2 ∨ q6 ∨ q7 ∨ q14 ∨ q4)
    (h63 : q2 ∨ q6 ∨ q8 ∨ q14 ∨ q3)
    (h64 : q2 ∨ q12 ∨ q7 ∨ q8 ∨ q4)
    (h65 : q2 ∨ q13 ∨ q8 ∨ q7 ∨ q3)
    (h66 : q3 ∨ q7 ∨ q6 ∨ q13 ∨ q4)
    (h67 : q3 ∨ q12 ∨ q6 ∨ q8 ∨ q4)
    (h68 : q1 ∨ q9 ∨ q12 ∨ q14 ∨ q4)
    (h69 : q1 ∨ q9 ∨ q13 ∨ q14 ∨ q3)
    (h70 : q1 ∨ q10 ∨ q12 ∨ q13 ∨ q4)
    (h71 : q1 ∨ q10 ∨ q14 ∨ q13 ∨ q2)
    (h72 : q1 ∨ q11 ∨ q13 ∨ q12 ∨ q3)
    (h73 : q1 ∨ q11 ∨ q14 ∨ q12 ∨ q2)
    (h74 : q2 ∨ q9 ∨ q10 ∨ q14 ∨ q4)
    (h75 : q2 ∨ q9 ∨ q11 ∨ q14 ∨ q3)
    (h76 : q2 ∨ q12 ∨ q10 ∨ q11 ∨ q4)
    (h77 : q2 ∨ q13 ∨ q11 ∨ q10 ∨ q3)
    (h78 : q3 ∨ q10 ∨ q9 ∨ q13 ∨ q4)
    (h79 : q3 ∨ q12 ∨ q9 ∨ q11 ∨ q4)
    (h80 : q5 ∨ q9 ∨ q12 ∨ q14 ∨ q8)
    (h81 : q5 ∨ q9 ∨ q13 ∨ q14 ∨ q7)
    (h82 : q5 ∨ q10 ∨ q12 ∨ q13 ∨ q8)
    (h83 : q5 ∨ q10 ∨ q14 ∨ q13 ∨ q6)
    (h84 : q5 ∨ q11 ∨ q13 ∨ q12 ∨ q7)
    (h85 : q5 ∨ q11 ∨ q14 ∨ q12 ∨ q6)
    (h86 : q6 ∨ q9 ∨ q10 ∨ q14 ∨ q8)
    (h87 : q6 ∨ q9 ∨ q11 ∨ q14 ∨ q7)
    (h88 : q6 ∨ q12 ∨ q10 ∨ q11 ∨ q8)
    (h89 : q6 ∨ q13 ∨ q11 ∨ q10 ∨ q7)
    (h90 : q7 ∨ q10 ∨ q9 ∨ q13 ∨ q8)
    (h91 : q7 ∨ q12 ∨ q9 ∨ q11 ∨ q8)
    (h92 : ¬ (q5 ∧ q6 ∧ q7 ∧ q8 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h93 : ¬ (q1 ∧ q2 ∧ q3 ∧ q4 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h94 : ¬ (q0 ∧ q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h95 : ¬ (q0 ∧ q2 ∧ q3 ∧ q4 ∧ q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h96 : ¬ (q1 ∧ q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h97 : ¬ (q2 ∧ q3 ∧ q4 ∧ q5 ∧ q12 ∧ q13 ∧ q14))
    (h98 : ¬ (q0 ∧ q1 ∧ q5 ∧ q12 ∧ q13 ∧ q14))
    (h99 : ¬ (q0 ∧ q1 ∧ q3 ∧ q4 ∧ q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h100 : ¬ (q2 ∧ q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h101 : ¬ (q1 ∧ q3 ∧ q4 ∧ q6 ∧ q10 ∧ q11 ∧ q14))
    (h102 : ¬ (q0 ∧ q2 ∧ q6 ∧ q10 ∧ q11 ∧ q14))
    (h103 : ¬ (q0 ∧ q3 ∧ q4 ∧ q7 ∧ q8 ∧ q9 ∧ q14))
    (h104 : ¬ (q1 ∧ q2 ∧ q7 ∧ q8 ∧ q9 ∧ q14))
    (h105 : ¬ (q3 ∧ q4 ∧ q5 ∧ q6 ∧ q9 ∧ q14))
    (h106 : ¬ (q0 ∧ q1 ∧ q2 ∧ q5 ∧ q6 ∧ q9 ∧ q14))
    (h107 : ¬ (q0 ∧ q1 ∧ q2 ∧ q4 ∧ q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h108 : ¬ (q3 ∧ q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h109 : ¬ (q1 ∧ q2 ∧ q4 ∧ q7 ∧ q9 ∧ q11 ∧ q13))
    (h110 : ¬ (q0 ∧ q3 ∧ q7 ∧ q9 ∧ q11 ∧ q13))
    (h111 : ¬ (q0 ∧ q2 ∧ q4 ∧ q6 ∧ q8 ∧ q10 ∧ q13))
    (h112 : ¬ (q1 ∧ q3 ∧ q6 ∧ q8 ∧ q10 ∧ q13))
    (h113 : ¬ (q2 ∧ q4 ∧ q5 ∧ q7 ∧ q10 ∧ q13))
    (h114 : ¬ (q0 ∧ q1 ∧ q3 ∧ q5 ∧ q7 ∧ q10 ∧ q13))
    (h115 : ¬ (q0 ∧ q1 ∧ q4 ∧ q5 ∧ q8 ∧ q11 ∧ q12))
    (h116 : ¬ (q2 ∧ q3 ∧ q5 ∧ q8 ∧ q11 ∧ q12))
    (h117 : ¬ (q1 ∧ q4 ∧ q6 ∧ q7 ∧ q11 ∧ q12))
    (h118 : ¬ (q0 ∧ q2 ∧ q3 ∧ q6 ∧ q7 ∧ q11 ∧ q12))
    (h119 : ¬ (q0 ∧ q4 ∧ q8 ∧ q9 ∧ q10 ∧ q12))
    (h120 : ¬ (q1 ∧ q2 ∧ q3 ∧ q8 ∧ q9 ∧ q10 ∧ q12))
    (h121 : ¬ (q4 ∧ q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12))
    (h122 : ¬ (q0 ∧ q1 ∧ q2 ∧ q3 ∧ q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12)) : False := by
  grind (splits := 100) only

set_option maxHeartbeats 8000000 in
theorem triple (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Prop)
    (h0 : q0 ∨ q1 ∨ q5)
    (h1 : q0 ∨ q2 ∨ q6)
    (h2 : q0 ∨ q3 ∨ q7)
    (h3 : q0 ∨ q4 ∨ q8)
    (h4 : q1 ∨ q2 ∨ q9)
    (h5 : q1 ∨ q3 ∨ q10)
    (h6 : q1 ∨ q4 ∨ q11)
    (h7 : q2 ∨ q3 ∨ q12)
    (h8 : q2 ∨ q4 ∨ q13)
    (h9 : q3 ∨ q4 ∨ q14)
    (h10 : q5 ∨ q6 ∨ q9)
    (h11 : q5 ∨ q7 ∨ q10)
    (h12 : q5 ∨ q8 ∨ q11)
    (h13 : q6 ∨ q7 ∨ q12)
    (h14 : q6 ∨ q8 ∨ q13)
    (h15 : q7 ∨ q8 ∨ q14)
    (h16 : q9 ∨ q10 ∨ q12)
    (h17 : q9 ∨ q11 ∨ q13)
    (h18 : q10 ∨ q11 ∨ q14)
    (h19 : q12 ∨ q13 ∨ q14)
    (h20 : ¬ (q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h21 : ¬ (q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h22 : ¬ (q5 ∧ q12 ∧ q13 ∧ q14))
    (h23 : ¬ (q5 ∧ q7 ∧ q8 ∧ q10 ∧ q11 ∧ q14))
    (h24 : ¬ (q6 ∧ q10 ∧ q11 ∧ q14))
    (h25 : ¬ (q7 ∧ q8 ∧ q9 ∧ q14))
    (h26 : ¬ (q5 ∧ q6 ∧ q9 ∧ q14))
    (h27 : ¬ (q5 ∧ q6 ∧ q8 ∧ q9 ∧ q11 ∧ q13))
    (h28 : ¬ (q7 ∧ q9 ∧ q11 ∧ q13))
    (h29 : ¬ (q6 ∧ q8 ∧ q10 ∧ q13))
    (h30 : ¬ (q5 ∧ q7 ∧ q10 ∧ q13))
    (h31 : ¬ (q5 ∧ q8 ∧ q11 ∧ q12))
    (h32 : ¬ (q6 ∧ q7 ∧ q11 ∧ q12))
    (h33 : ¬ (q8 ∧ q9 ∧ q10 ∧ q12))
    (h34 : ¬ (q5 ∧ q6 ∧ q7 ∧ q9 ∧ q10 ∧ q12))
    (h35 : ¬ (q9 ∧ q10 ∧ q11 ∧ q12 ∧ q13 ∧ q14))
    (h36 : ¬ (q2 ∧ q3 ∧ q4 ∧ q12 ∧ q13 ∧ q14))
    (h37 : ¬ (q1 ∧ q12 ∧ q13 ∧ q14))
    (h38 : ¬ (q1 ∧ q3 ∧ q4 ∧ q10 ∧ q11 ∧ q14))
    (h39 : ¬ (q2 ∧ q10 ∧ q11 ∧ q14))
    (h40 : ¬ (q3 ∧ q4 ∧ q9 ∧ q14))
    (h41 : ¬ (q1 ∧ q2 ∧ q9 ∧ q14))
    (h42 : ¬ (q1 ∧ q2 ∧ q4 ∧ q9 ∧ q11 ∧ q13))
    (h43 : ¬ (q3 ∧ q9 ∧ q11 ∧ q13))
    (h44 : ¬ (q2 ∧ q4 ∧ q10 ∧ q13))
    (h45 : ¬ (q1 ∧ q3 ∧ q10 ∧ q13))
    (h46 : ¬ (q1 ∧ q4 ∧ q11 ∧ q12))
    (h47 : ¬ (q2 ∧ q3 ∧ q11 ∧ q12))
    (h48 : ¬ (q4 ∧ q9 ∧ q10 ∧ q12))
    (h49 : ¬ (q1 ∧ q2 ∧ q3 ∧ q9 ∧ q10 ∧ q12))
    (h50 : ¬ (q6 ∧ q7 ∧ q8 ∧ q12 ∧ q13 ∧ q14))
    (h51 : ¬ (q2 ∧ q3 ∧ q4 ∧ q12 ∧ q13 ∧ q14))
    (h52 : ¬ (q0 ∧ q12 ∧ q13 ∧ q14))
    (h53 : ¬ (q0 ∧ q3 ∧ q4 ∧ q7 ∧ q8 ∧ q14))
    (h54 : ¬ (q2 ∧ q7 ∧ q8 ∧ q14))
    (h55 : ¬ (q3 ∧ q4 ∧ q6 ∧ q14))
    (h56 : ¬ (q0 ∧ q2 ∧ q6 ∧ q14))
    (h57 : ¬ (q0 ∧ q2 ∧ q4 ∧ q6 ∧ q8 ∧ q13))
    (h58 : ¬ (q3 ∧ q6 ∧ q8 ∧ q13))
    (h59 : ¬ (q2 ∧ q4 ∧ q7 ∧ q13))
    (h60 : ¬ (q0 ∧ q3 ∧ q7 ∧ q13))
    (h61 : ¬ (q0 ∧ q4 ∧ q8 ∧ q12))
    (h62 : ¬ (q2 ∧ q3 ∧ q8 ∧ q12))
    (h63 : ¬ (q4 ∧ q6 ∧ q7 ∧ q12))
    (h64 : ¬ (q0 ∧ q2 ∧ q3 ∧ q6 ∧ q7 ∧ q12)) : False := by
  grind (splits := 100) only

end SixOdd

/- Two more short moves turn a triangle-free obstruction on six labels
into a bipartite graph. Otherwise a five-cycle could be moved to at least
three distinct five-element subsets, impossible without a triangle. -/

namespace SixOdd
open Finset SixReturnMotion ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} (M : DFA α Q) (a : α)
  (e : SixReturnMotion.I→Q) (c : Q→SixReturnMotion.I)
  (k : ℕ) (entry : ∀ q,M.step q a=e (c q))
  (full : ∀ i : SixReturnMotion.I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)

def Travel (K : ℕ) (x y : SixReturnMotion.I) := ∃ (f : Perm) (w : List α),w.length≤K ∧ f x=y ∧
  ∀ i,M.evalFrom (e i) w=e (f i)

include entry full
theorem escape (x : SixReturnMotion.I) (D : Finset SixReturnMotion.I) (h : D.card<6) :
    ∃ y,y∉D ∧ Travel M e ((k+1)*D.card) x y := by
  classical
  obtain ⟨j,hj⟩ : ∃ j,j∉D := by
    by_contra! all
    have eq := eq_univ_of_forall all
    simp [eq,SixReturnMotion.I] at h
  let A := generator M e c k
  obtain ⟨g,hg⟩ : j∈MulAction.orbit (Subgroup.closure A) x := (full x) ▸ Set.mem_univ _
  change g.val x=j at hg
  obtain ⟨v,hv⟩ := positive A g
  obtain ⟨w,out,wl⟩ := short_exit (action A) x D ⟨v,by rw [hv,hg];exact hj⟩
  obtain ⟨f,hf⟩ := eval_perm A w
  obtain ⟨u,ul,hu⟩ := raw_word M a e c entry k w
  exact ⟨_,out,f,u,ul.trans (Nat.mul_le_mul_left (k+1) wl),(hf _).symm,fun i => by rw [hu,hf]⟩

theorem spread (x : SixReturnMotion.I) :
    ∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ Travel M e (2*(k+1)) x y ∧ Travel M e (2*(k+1)) x z := by
  obtain ⟨y,hy,p,u,ul,pu,eff⟩ := escape M a e c k entry full x {x} (by simp)
  have xy : x≠y := (show y≠x by simpa using hy).symm
  obtain ⟨z,hz,q,v,vl,qv,eff'⟩ := escape M a e c k entry full x {x,y} (by simp [xy])
  simp only [mem_insert,mem_singleton,not_or] at hz
  exact ⟨y,z,xy,Ne.symm hz.1,Ne.symm hz.2,⟨p,u,by simp at ul;omega,pu,eff⟩,
    ⟨q,v,by simp [xy] at vl;omega,qv,eff'⟩⟩

end SixOdd

namespace SixOdd
abbrev I := Fin 6
def Good (q : I→I→Prop) (m : ℕ) :=
  ∃ c : I→Fin 2,∀ i j,i.val≠m → j.val≠m → c i=c j → q i j

def denyPattern (q : I→I→Prop) (m : ℕ) (c : I→Fin 2) : Prop :=
  (if decide (0≠m ∧ 1≠m ∧ c 0=c 1)=true then q 0 1 else True) ∧
  (if decide (0≠m ∧ 2≠m ∧ c 0=c 2)=true then q 0 2 else True) ∧
  (if decide (0≠m ∧ 3≠m ∧ c 0=c 3)=true then q 0 3 else True) ∧
  (if decide (0≠m ∧ 4≠m ∧ c 0=c 4)=true then q 0 4 else True) ∧
  (if decide (0≠m ∧ 5≠m ∧ c 0=c 5)=true then q 0 5 else True) ∧
  (if decide (1≠m ∧ 2≠m ∧ c 1=c 2)=true then q 1 2 else True) ∧
  (if decide (1≠m ∧ 3≠m ∧ c 1=c 3)=true then q 1 3 else True) ∧
  (if decide (1≠m ∧ 4≠m ∧ c 1=c 4)=true then q 1 4 else True) ∧
  (if decide (1≠m ∧ 5≠m ∧ c 1=c 5)=true then q 1 5 else True) ∧
  (if decide (2≠m ∧ 3≠m ∧ c 2=c 3)=true then q 2 3 else True) ∧
  (if decide (2≠m ∧ 4≠m ∧ c 2=c 4)=true then q 2 4 else True) ∧
  (if decide (2≠m ∧ 5≠m ∧ c 2=c 5)=true then q 2 5 else True) ∧
  (if decide (3≠m ∧ 4≠m ∧ c 3=c 4)=true then q 3 4 else True) ∧
  (if decide (3≠m ∧ 5≠m ∧ c 3=c 5)=true then q 3 5 else True) ∧
  (if decide (4≠m ∧ 5≠m ∧ c 4=c 5)=true then q 4 5 else True)
set_option maxHeartbeats 2000000 in
theorem denied (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (m : ℕ) (bad : ¬Good q m) (c : I→Fin 2) : ¬denyPattern q m c := by
  intro h
  apply bad
  refine ⟨c,?_⟩
  have up (i j : I) (lt : i<j) (ni : i.val≠m) (nj : j.val≠m) (eq : c i=c j) : q i j := by
    rcases h with ⟨h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45⟩
    have get {P : Prop} {b : Bool} (x : if b=true then P else True) (y : b=true) : P := by simpa [y] using x
    fin_cases i <;> fin_cases j
    · exact False.elim ((by decide : ¬(0:I)<0) lt)
    · exact get h01 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h02 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h03 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h04 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h05 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(1:I)<0) lt)
    · exact False.elim ((by decide : ¬(1:I)<1) lt)
    · exact get h12 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h13 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h14 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h15 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(2:I)<0) lt)
    · exact False.elim ((by decide : ¬(2:I)<1) lt)
    · exact False.elim ((by decide : ¬(2:I)<2) lt)
    · exact get h23 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h24 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h25 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(3:I)<0) lt)
    · exact False.elim ((by decide : ¬(3:I)<1) lt)
    · exact False.elim ((by decide : ¬(3:I)<2) lt)
    · exact False.elim ((by decide : ¬(3:I)<3) lt)
    · exact get h34 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact get h35 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(4:I)<0) lt)
    · exact False.elim ((by decide : ¬(4:I)<1) lt)
    · exact False.elim ((by decide : ¬(4:I)<2) lt)
    · exact False.elim ((by decide : ¬(4:I)<3) lt)
    · exact False.elim ((by decide : ¬(4:I)<4) lt)
    · exact get h45 (decide_eq_true ⟨ni,nj,eq⟩)
    · exact False.elim ((by decide : ¬(5:I)<0) lt)
    · exact False.elim ((by decide : ¬(5:I)<1) lt)
    · exact False.elim ((by decide : ¬(5:I)<2) lt)
    · exact False.elim ((by decide : ¬(5:I)<3) lt)
    · exact False.elim ((by decide : ¬(5:I)<4) lt)
    · exact False.elim ((by decide : ¬(5:I)<5) lt)
  intro i j ni nj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact up i j lt ni nj eq
  · subst j;exact refl _
  · exact sym _ _ (up j i gt nj ni eq.symm)

def arc (q : I→I→Prop) (i j : I) := q (min i j) (max i j)
theorem parity (a b c d e : Fin 2) : a=b ∨ b=c ∨ c=d ∨ d=e ∨ e=a := by
  revert a b c d e;decide

set_option maxHeartbeats 8000000 in
theorem findHole (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (bad6 : ¬Good q 6) : ∃ m : I,¬Good q m.val := by
  by_contra! all
  have gap (m i j k l r : I) (out : i≠m ∧ j≠m ∧ k≠m ∧ l≠m ∧ r≠m) :
      arc q i j ∨ arc q j k ∨ arc q k l ∨ arc q l r ∨ arc q r i := by
    obtain ⟨c,h⟩ := all m
    have link (u v : I) (um : u≠m) (vm : v≠m) (e : c u=c v) : arc q u v := by
      have yes := h u v (fun z => um (Fin.ext z)) (fun z => vm (Fin.ext z)) e
      rcases le_total u v with le|le
      · simpa [arc,min_eq_left le,max_eq_right le] using yes
      · simpa [arc,min_eq_right le,max_eq_left le] using sym u v yes
    obtain ⟨a,b,d,f,g⟩ := out
    rcases parity (c i) (c j) (c k) (c l) (c r) with e|e|e|e|e
    · exact Or.inl (link _ _ a b e)
    · exact Or.inr (Or.inl (link _ _ b d e))
    · exact Or.inr (Or.inr (Or.inl (link _ _ d f e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (link _ _ f g e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (link _ _ g a e))))
  apply full (q 0 1) (q 0 2) (q 0 3) (q 0 4) (q 0 5) (q 1 2) (q 1 3) (q 1 4) (q 1 5) (q 2 3) (q 2 4) (q 2 5) (q 3 4) (q 3 5) (q 4 5)
  · exact tri 0 1 2
  · exact tri 0 1 3
  · exact tri 0 1 4
  · exact tri 0 1 5
  · exact tri 0 2 3
  · exact tri 0 2 4
  · exact tri 0 2 5
  · exact tri 0 3 4
  · exact tri 0 3 5
  · exact tri 0 4 5
  · exact tri 1 2 3
  · exact tri 1 2 4
  · exact tri 1 2 5
  · exact tri 1 3 4
  · exact tri 1 3 5
  · exact tri 1 4 5
  · exact tri 2 3 4
  · exact tri 2 3 5
  · exact tri 2 4 5
  · exact tri 3 4 5
  · exact gap 5 0 1 2 3 4 (by decide)
  · exact gap 5 0 1 2 4 3 (by decide)
  · exact gap 5 0 1 3 2 4 (by decide)
  · exact gap 5 0 1 3 4 2 (by decide)
  · exact gap 5 0 1 4 2 3 (by decide)
  · exact gap 5 0 1 4 3 2 (by decide)
  · exact gap 5 0 2 1 3 4 (by decide)
  · exact gap 5 0 2 1 4 3 (by decide)
  · exact gap 5 0 2 3 1 4 (by decide)
  · exact gap 5 0 2 4 1 3 (by decide)
  · exact gap 5 0 3 1 2 4 (by decide)
  · exact gap 5 0 3 2 1 4 (by decide)
  · exact gap 4 0 1 2 3 5 (by decide)
  · exact gap 4 0 1 2 5 3 (by decide)
  · exact gap 4 0 1 3 2 5 (by decide)
  · exact gap 4 0 1 3 5 2 (by decide)
  · exact gap 4 0 1 5 2 3 (by decide)
  · exact gap 4 0 1 5 3 2 (by decide)
  · exact gap 4 0 2 1 3 5 (by decide)
  · exact gap 4 0 2 1 5 3 (by decide)
  · exact gap 4 0 2 3 1 5 (by decide)
  · exact gap 4 0 2 5 1 3 (by decide)
  · exact gap 4 0 3 1 2 5 (by decide)
  · exact gap 4 0 3 2 1 5 (by decide)
  · exact gap 3 0 1 2 4 5 (by decide)
  · exact gap 3 0 1 2 5 4 (by decide)
  · exact gap 3 0 1 4 2 5 (by decide)
  · exact gap 3 0 1 4 5 2 (by decide)
  · exact gap 3 0 1 5 2 4 (by decide)
  · exact gap 3 0 1 5 4 2 (by decide)
  · exact gap 3 0 2 1 4 5 (by decide)
  · exact gap 3 0 2 1 5 4 (by decide)
  · exact gap 3 0 2 4 1 5 (by decide)
  · exact gap 3 0 2 5 1 4 (by decide)
  · exact gap 3 0 4 1 2 5 (by decide)
  · exact gap 3 0 4 2 1 5 (by decide)
  · exact gap 2 0 1 3 4 5 (by decide)
  · exact gap 2 0 1 3 5 4 (by decide)
  · exact gap 2 0 1 4 3 5 (by decide)
  · exact gap 2 0 1 4 5 3 (by decide)
  · exact gap 2 0 1 5 3 4 (by decide)
  · exact gap 2 0 1 5 4 3 (by decide)
  · exact gap 2 0 3 1 4 5 (by decide)
  · exact gap 2 0 3 1 5 4 (by decide)
  · exact gap 2 0 3 4 1 5 (by decide)
  · exact gap 2 0 3 5 1 4 (by decide)
  · exact gap 2 0 4 1 3 5 (by decide)
  · exact gap 2 0 4 3 1 5 (by decide)
  · exact gap 1 0 2 3 4 5 (by decide)
  · exact gap 1 0 2 3 5 4 (by decide)
  · exact gap 1 0 2 4 3 5 (by decide)
  · exact gap 1 0 2 4 5 3 (by decide)
  · exact gap 1 0 2 5 3 4 (by decide)
  · exact gap 1 0 2 5 4 3 (by decide)
  · exact gap 1 0 3 2 4 5 (by decide)
  · exact gap 1 0 3 2 5 4 (by decide)
  · exact gap 1 0 3 4 2 5 (by decide)
  · exact gap 1 0 3 5 2 4 (by decide)
  · exact gap 1 0 4 2 3 5 (by decide)
  · exact gap 1 0 4 3 2 5 (by decide)
  · exact gap 0 1 2 3 4 5 (by decide)
  · exact gap 0 1 2 3 5 4 (by decide)
  · exact gap 0 1 2 4 3 5 (by decide)
  · exact gap 0 1 2 4 5 3 (by decide)
  · exact gap 0 1 2 5 3 4 (by decide)
  · exact gap 0 1 2 5 4 3 (by decide)
  · exact gap 0 1 3 2 4 5 (by decide)
  · exact gap 0 1 3 2 5 4 (by decide)
  · exact gap 0 1 3 4 2 5 (by decide)
  · exact gap 0 1 3 5 2 4 (by decide)
  · exact gap 0 1 4 2 3 5 (by decide)
  · exact gap 0 1 4 3 2 5 (by decide)
  · rintro ⟨h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h1,h2,h3,h4,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,0,0,0,0] ⟨trivial,h1,h2,h3,h4,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h0,h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,0,0,0,0] ⟨h0,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h0,h2,h3,h4,h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,1,0,0,0] ⟨h0,trivial,h2,h3,h4,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,1,0,0,0] ⟨trivial,h1,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h5,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,1,0,0,0] ⟨trivial,trivial,h2,h3,h4,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h1,h5,h12,h13,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,1,0,0,0] ⟨h0,h1,trivial,trivial,trivial,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h1,h3,h4,h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,0,1,0,0] ⟨h0,h1,trivial,h3,h4,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h2,h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h1,h3,h4,h6,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,0,1,0,0] ⟨trivial,h1,trivial,h3,h4,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h6,h10,h11,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,0,1,0,0] ⟨h0,trivial,h2,trivial,trivial,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h0,h3,h4,h7,h8,h9,h14⟩
    exact denied q refl sym 6 bad6 ![0,0,1,1,0,0] ⟨h0,trivial,trivial,h3,h4,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h7,h8,h9,h14⟩
    exact denied q refl sym 6 bad6 ![1,0,1,1,0,0] ⟨trivial,h1,h2,trivial,trivial,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h5,h6,h9,h14⟩
    exact denied q refl sym 6 bad6 ![0,1,1,1,0,0] ⟨trivial,trivial,trivial,h3,h4,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h1,h2,h5,h6,h9,h14⟩
    exact denied q refl sym 6 bad6 ![1,1,1,1,0,0] ⟨h0,h1,h2,trivial,trivial,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h1,h2,h4,h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![0,0,0,0,1,0] ⟨h0,h1,h2,trivial,h4,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h3,h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h1,h2,h4,h7,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![0,1,0,0,1,0] ⟨trivial,h1,h2,trivial,h4,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h0,h3,h7,h9,h11,h13⟩
    exact denied q refl sym 6 bad6 ![1,1,0,0,1,0] ⟨h0,trivial,trivial,h3,trivial,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h0,h2,h4,h6,h8,h10,h13⟩
    exact denied q refl sym 6 bad6 ![0,0,1,0,1,0] ⟨h0,trivial,h2,trivial,h4,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h3,h6,h8,h10,h13⟩
    exact denied q refl sym 6 bad6 ![1,0,1,0,1,0] ⟨trivial,h1,trivial,h3,trivial,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h5,h7,h10,h13⟩
    exact denied q refl sym 6 bad6 ![0,1,1,0,1,0] ⟨trivial,trivial,h2,trivial,h4,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h1,h3,h5,h7,h10,h13⟩
    exact denied q refl sym 6 bad6 ![1,1,1,0,1,0] ⟨h0,h1,trivial,h3,trivial,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h1,h4,h5,h8,h11,h12⟩
    exact denied q refl sym 6 bad6 ![0,0,0,1,1,0] ⟨h0,h1,trivial,trivial,h4,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h5,h8,h11,h12⟩
    exact denied q refl sym 6 bad6 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h1,h4,h6,h7,h11,h12⟩
    exact denied q refl sym 6 bad6 ![0,1,0,1,1,0] ⟨trivial,h1,trivial,trivial,h4,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h0,h2,h3,h6,h7,h11,h12⟩
    exact denied q refl sym 6 bad6 ![1,1,0,1,1,0] ⟨h0,trivial,h2,h3,trivial,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h0,h4,h8,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![0,0,1,1,1,0] ⟨h0,trivial,trivial,trivial,h4,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h1,h2,h3,h8,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![1,0,1,1,1,0] ⟨trivial,h1,h2,h3,trivial,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h4,h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![0,1,1,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h0,h1,h2,h3,h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 6 bad6 ![1,1,1,1,1,0] ⟨h0,h1,h2,h3,trivial,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩

set_option maxHeartbeats 8000000 in
theorem noThree (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (bad0 : ¬Good q 0) (bad1 : ¬Good q 1)
    (bad2 : ¬Good q 2) : False := by
  apply triple (q 0 1) (q 0 2) (q 0 3) (q 0 4) (q 0 5) (q 1 2) (q 1 3) (q 1 4) (q 1 5) (q 2 3) (q 2 4) (q 2 5) (q 3 4) (q 3 5) (q 4 5)
  · exact tri 0 1 2
  · exact tri 0 1 3
  · exact tri 0 1 4
  · exact tri 0 1 5
  · exact tri 0 2 3
  · exact tri 0 2 4
  · exact tri 0 2 5
  · exact tri 0 3 4
  · exact tri 0 3 5
  · exact tri 0 4 5
  · exact tri 1 2 3
  · exact tri 1 2 4
  · exact tri 1 2 5
  · exact tri 1 3 4
  · exact tri 1 3 5
  · exact tri 1 4 5
  · exact tri 2 3 4
  · exact tri 2 3 5
  · exact tri 2 4 5
  · exact tri 3 4 5
  · rintro ⟨h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,1,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h5,h12,h13,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,1,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h5,h7,h8,h10,h11,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,0,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,h7,h8,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h6,h10,h11,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,0,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h7,h8,h9,h14⟩
    exact denied q refl sym 0 bad0 ![0,0,1,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,h7,h8,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h5,h6,h9,h14⟩
    exact denied q refl sym 0 bad0 ![0,1,1,1,0,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h5,h6,h8,h9,h11,h13⟩
    exact denied q refl sym 0 bad0 ![0,0,0,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,trivial,h8,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h7,h9,h11,h13⟩
    exact denied q refl sym 0 bad0 ![0,1,0,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,h7,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h6,h8,h10,h13⟩
    exact denied q refl sym 0 bad0 ![0,0,1,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,trivial,h8,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h5,h7,h10,h13⟩
    exact denied q refl sym 0 bad0 ![0,1,1,0,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,h7,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h5,h8,h11,h12⟩
    exact denied q refl sym 0 bad0 ![0,0,0,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,trivial,trivial,h8,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h6,h7,h11,h12⟩
    exact denied q refl sym 0 bad0 ![0,1,0,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h8,h9,h10,h12⟩
    exact denied q refl sym 0 bad0 ![0,0,1,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h8,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h5,h6,h7,h9,h10,h12⟩
    exact denied q refl sym 0 bad0 ![0,1,1,1,1,0] ⟨trivial,trivial,trivial,trivial,trivial,h5,h6,h7,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h9,h10,h11,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h9,h10,h11,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,1,0,0,0] ⟨trivial,trivial,h2,h3,h4,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h12,h13,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,1,0,0,0] ⟨trivial,h1,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h1,h3,h4,h10,h11,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,0,1,0,0] ⟨trivial,h1,trivial,h3,h4,trivial,trivial,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h2,h10,h11,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h10,h11,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h9,h14⟩
    exact denied q refl sym 1 bad1 ![0,0,1,1,0,0] ⟨trivial,trivial,trivial,h3,h4,trivial,trivial,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h9,h14⟩
    exact denied q refl sym 1 bad1 ![1,0,1,1,0,0] ⟨trivial,h1,h2,trivial,trivial,trivial,trivial,trivial,trivial,h9,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h1,h2,h4,h9,h11,h13⟩
    exact denied q refl sym 1 bad1 ![0,0,0,0,1,0] ⟨trivial,h1,h2,trivial,h4,trivial,trivial,trivial,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h3,h9,h11,h13⟩
    exact denied q refl sym 1 bad1 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,trivial,trivial,trivial,trivial,h9,trivial,h11,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h10,h13⟩
    exact denied q refl sym 1 bad1 ![0,0,1,0,1,0] ⟨trivial,trivial,h2,trivial,h4,trivial,trivial,trivial,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h3,h10,h13⟩
    exact denied q refl sym 1 bad1 ![1,0,1,0,1,0] ⟨trivial,h1,trivial,h3,trivial,trivial,trivial,trivial,trivial,trivial,h10,trivial,trivial,h13,trivial⟩
  · rintro ⟨h1,h4,h11,h12⟩
    exact denied q refl sym 1 bad1 ![0,0,0,1,1,0] ⟨trivial,h1,trivial,trivial,h4,trivial,trivial,trivial,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h11,h12⟩
    exact denied q refl sym 1 bad1 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h11,h12,trivial,trivial⟩
  · rintro ⟨h4,h9,h10,h12⟩
    exact denied q refl sym 1 bad1 ![0,0,1,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,trivial,trivial,trivial,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h1,h2,h3,h9,h10,h12⟩
    exact denied q refl sym 1 bad1 ![1,0,1,1,1,0] ⟨trivial,h1,h2,h3,trivial,trivial,trivial,trivial,trivial,h9,h10,trivial,h12,trivial,trivial⟩
  · rintro ⟨h6,h7,h8,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![1,0,0,0,0,0] ⟨trivial,trivial,trivial,trivial,trivial,trivial,h6,h7,h8,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h2,h3,h4,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![0,1,0,0,0,0] ⟨trivial,trivial,h2,h3,h4,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h12,h13,h14⟩
    exact denied q refl sym 2 bad2 ![1,1,0,0,0,0] ⟨h0,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h12,h13,h14⟩
  · rintro ⟨h0,h3,h4,h7,h8,h14⟩
    exact denied q refl sym 2 bad2 ![0,0,0,1,0,0] ⟨h0,trivial,trivial,h3,h4,trivial,trivial,h7,h8,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h2,h7,h8,h14⟩
    exact denied q refl sym 2 bad2 ![1,0,0,1,0,0] ⟨trivial,trivial,h2,trivial,trivial,trivial,trivial,h7,h8,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h3,h4,h6,h14⟩
    exact denied q refl sym 2 bad2 ![0,1,0,1,0,0] ⟨trivial,trivial,trivial,h3,h4,trivial,h6,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h6,h14⟩
    exact denied q refl sym 2 bad2 ![1,1,0,1,0,0] ⟨h0,trivial,h2,trivial,trivial,trivial,h6,trivial,trivial,trivial,trivial,trivial,trivial,trivial,h14⟩
  · rintro ⟨h0,h2,h4,h6,h8,h13⟩
    exact denied q refl sym 2 bad2 ![0,0,0,0,1,0] ⟨h0,trivial,h2,trivial,h4,trivial,h6,trivial,h8,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h3,h6,h8,h13⟩
    exact denied q refl sym 2 bad2 ![1,0,0,0,1,0] ⟨trivial,trivial,trivial,h3,trivial,trivial,h6,trivial,h8,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h2,h4,h7,h13⟩
    exact denied q refl sym 2 bad2 ![0,1,0,0,1,0] ⟨trivial,trivial,h2,trivial,h4,trivial,trivial,h7,trivial,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h3,h7,h13⟩
    exact denied q refl sym 2 bad2 ![1,1,0,0,1,0] ⟨h0,trivial,trivial,h3,trivial,trivial,trivial,h7,trivial,trivial,trivial,trivial,trivial,h13,trivial⟩
  · rintro ⟨h0,h4,h8,h12⟩
    exact denied q refl sym 2 bad2 ![0,0,0,1,1,0] ⟨h0,trivial,trivial,trivial,h4,trivial,trivial,trivial,h8,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h2,h3,h8,h12⟩
    exact denied q refl sym 2 bad2 ![1,0,0,1,1,0] ⟨trivial,trivial,h2,h3,trivial,trivial,trivial,trivial,h8,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h4,h6,h7,h12⟩
    exact denied q refl sym 2 bad2 ![0,1,0,1,1,0] ⟨trivial,trivial,trivial,trivial,h4,trivial,h6,h7,trivial,trivial,trivial,trivial,h12,trivial,trivial⟩
  · rintro ⟨h0,h2,h3,h6,h7,h12⟩
    exact denied q refl sym 2 bad2 ![1,1,0,1,1,0] ⟨h0,trivial,h2,h3,trivial,trivial,h6,h7,trivial,trivial,trivial,trivial,h12,trivial,trivial⟩
end SixOdd

namespace SixOdd
open Finset ChromaticFive
variable {α Q : Type*}
private theorem everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
    Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
  classical
  by_contra! bad
  obtain ⟨xy,xz,yz⟩ := bad
  have xy' : ¬ Cheap M B y x := fun a => xy a.symm
  have xz' : ¬ Cheap M B z x := fun a => xz a.symm
  have yz' : ¬ Cheap M B z y := fun a => yz a.symm
  have nxy : x≠y := fun e => xy (e ▸ Cheap.refl _ _ _)
  have nxz : x≠z := fun e => xz (e ▸ Cheap.refl _ _ _)
  have nyz : y≠z := fun e => yz (e ▸ Cheap.refl _ _ _)
  have nyx := nxy.symm
  have nzx := nxz.symm
  have nzy := nyz.symm
  let s : Fin 3→Q := ![x,y,z]
  have si : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [s]
  obtain ⟨i,j,diff,ed⟩ := h s si
  fin_cases i <;> fin_cases j <;> simp_all [s]



theorem choose (x y z : I) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ f : Equiv.Perm I,f 0=x ∧ f 1=y ∧ f 2=z := by
  let p := Equiv.swap 0 x
  have px : p 0=x := Equiv.swap_apply_left _ _
  let q := (Equiv.swap 1 (p.symm y)).trans p
  have qx : q 0=x := by
    have out : (0:I)≠p.symm y := fun h => xy (by rw [←px,h,Equiv.apply_symm_apply])
    simp [q,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠1) out,px]
  have qy : q 1=y := by simp [q]
  let r := (Equiv.swap 2 (q.symm z)).trans q
  refine ⟨r,?_,?_,by simp [r]⟩
  · have out : (0:I)≠q.symm z := fun h => xz (by rw [←qx,h,Equiv.apply_symm_apply])
    simp [r,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠2) out,qx]
  · have out : (1:I)≠q.symm z := fun h => yz (by rw [←qy,h,Equiv.apply_symm_apply])
    simp [r,Equiv.swap_apply_of_ne_of_ne (by decide : (1:I)≠2) out,qy]

theorem cap (q : I→I→Prop) (refl : ∀ i,q i i) (sym : ∀ i j,q i j → q j i)
    (tri : ∀ i j k,q i j ∨ q i k ∨ q j k) (x y z : I) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (bx : ¬Good q x.val) (by' : ¬Good q y.val) (bz : ¬Good q z.val) : False := by
  obtain ⟨f,hx,hy,hz⟩ := choose x y z xy xz yz
  let r (i j : I) := q (f i) (f j)
  have lift (i : I) (h : ¬Good q (f i).val) : ¬Good r i.val := by
    rintro ⟨p,cp⟩
    apply h
    refine ⟨p ∘ f.symm,?_⟩
    intro a b ai bi eq
    have ne (d : I) (nd : d.val≠(f i).val) : (f.symm d).val ≠ i.val := by
      intro e
      have he := Fin.ext e
      exact nd (by rw [←he,Equiv.apply_symm_apply])
    have h' := cp (f.symm a) (f.symm b) (ne a ai) (ne b bi) eq
    simpa [r] using h'
  exact noThree r (fun i => refl (f i)) (fun i j => sym (f i) (f j))
    (fun i j k => tri (f i) (f j) (f k)) (lift 0 (by rwa [hx])) (lift 1 (by rwa [hy]))
    (lift 2 (by rwa [hz]))

theorem colorTwo (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (k : ℕ) (entry : ∀ q,M.step q a=e (c q))
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (SixReturnMotion.generator M e c k)) i=Set.univ)
    (B : ℕ) (hit : PairIn M 3 B) :
    ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (B+2*(k+1)) (e i) (e j) := by
  classical
  let q (K : ℕ) (i j : I) := Cheap M K (e i) (e j)
  have tri (i j k : I) : q B i j ∨ q B i k ∨ q B j k := everyThree M hit _ _ _
  have up {i j : I} (h : q B i j) : q (B+2*(k+1)) i j := by
    obtain ⟨w,wl,eff⟩ := h
    exact ⟨w,by omega,eff⟩
  have tri' (i j r : I) : q (B+2*(k+1)) i j ∨ q (B+2*(k+1)) i r ∨ q (B+2*(k+1)) j r :=
    (tri i j r).imp up (Or.imp up up)
  by_contra fail
  have bad : ¬Good (q (B+2*(k+1))) 6 := by
    rintro ⟨p,cp⟩
    exact fail ⟨p,fun i j => cp i j (by omega) (by omega)⟩
  obtain ⟨x,bx⟩ := findHole (q (B+2*(k+1))) (fun i => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri' bad
  obtain ⟨y,z,xy,xz,yz,g,h⟩ := spread M a e c k entry full x
  have carry (s : I) (tr : Travel M e (2*(k+1)) x s) : ¬Good (q B) s.val := by
    obtain ⟨p,w,wl,px,eff⟩ := tr
    rintro ⟨paint,cp⟩
    apply bx
    refine ⟨paint ∘ p,?_⟩
    intro i j ix jx eq
    have ne (i : I) (ix : i.val≠x.val) : (p i).val≠s.val := fun e =>
      ix (congrArg Fin.val (p.injective ((Fin.ext e).trans px.symm)))
    obtain ⟨v,vl,hit'⟩ := cp _ _ (ne i ix) (ne j jx) eq
    exact ⟨w++v,by simp only [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,eff,eff,hit']⟩
  exact cap (q B) (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri x y z xy xz yz
    (carry x ⟨1,[],by simp,rfl,fun _ => rfl⟩) (carry y g) (carry z h)
end SixOdd

namespace OddRoute
open ChromaticFive EdgeOrbitSix

open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem bound {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+9*(k+1)+10*(l+1)+3*N := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  obtain ⟨u,T,tc,lands,ul⟩ := TwoPriceSixPrefix.to_three M a e c entry l k lk chain full v bad
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨color,_,tight⟩ := ColorBall.kernel A price ((k+1)+1*(l+1)) ((k+1)+2*(l+1)) ((k+1)+3*(l+1))
    (grow 1) (grow 2) (grow 3) (by omega) {x,y} (card_pair ne)

  let B := (k+1)+2*(l+1)+((k+1)+1*(l+1))
  have easy (i j : I) (eq : color i=color j) : Cheap M (B+h.length) (e i) (e j) := by
    rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
    · exact Cheap.refl _ _ _
    obtain ⟨r,rl,act⟩ := raw w
    have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
      have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
      rw [DFA.evalFrom_of_append,act,gate]
      rcases mem_insert.mp mem with one|two
      · rw [one,hit]
      · rw [mem_singleton.mp two]
    exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
      (same i (by simp)).trans (same j (by simp)).symm⟩
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
  obtain ⟨col,ok⟩ := SixOdd.colorTwo M a e c k entry full _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands r
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [B,h,n] at zl wl; simp only [List.length_append];omega⟩



theorem fourteen {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (p4 : ∀ w : List α,w.length≤4 → Function.Injective (row M e c w))
    (either : (∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ) ∨
      (∀ w : List α,w.length≤5 → Function.Injective (row M e c w))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤166 := by
  classical
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have close : v.length≤9 := by simp [n] at vl;omega
  by_cases full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ
  · by_cases p7 : ∀ w : List α,w.length≤7 → Function.Injective (row M e c w)
    · have chain := LateSix.noChain M reach e c onto 2 4 7 (by decide) (by decide)
        (by omega) p7 ⟨v,bad⟩
      obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 2 4 (by decide) chain full v bad
      exact ⟨w,hw,by omega⟩
    push Not at p7
    obtain ⟨s,sl,loss⟩ := p7
    have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 3 4 (by decide) (by omega) p4
    obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 3 4 (by decide) chain full s loss
    exact ⟨w,hw,by omega⟩
  have p5 := either.resolve_left full
  have full5 := full_orbit M reach a e c ei entry 5 (by omega) p5
  have chain := TwoPoolInheritance.inherit M reach e c ei onto 1 4 5 (by decide) (by decide)
    (by omega) p5 full
  obtain ⟨w,hw,wl⟩ := bound M hs a e c entry 14 n (by decide) 1 5 (by decide) chain full5 v bad
  exact ⟨w,hw,by omega⟩

end OddRoute


namespace Fourteen
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

/-- A non-transitive radius-four action can wait only one more layer.
When the fifth layer collides, either a four-image prefix costs at most
seventeen symbols or the two physical blocks give the entire reset. -/
theorem afterFour (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (n : Fintype.card Q=14)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (four : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
  classical
  by_cases either : (∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c 4)) i=Set.univ) ∨
      (∀ w : List α,w.length≤5 → Function.Injective (row M e c w))
  · obtain ⟨w,hw,wl⟩ := OddRoute.fourteen M hs a n reach e c ei onto entry four either
    exact ⟨w,hw,by omega⟩
  obtain ⟨full,five⟩ := not_or.mp either
  push Not at five
  obtain ⟨v,vl,bad⟩ := five
  have cut : BoundaryOutput.Result M 1 6 2 6 10 := by
    have z := SparseGate.boundary M reach e c ei onto [a] entry 1 4 4 (by decide) (by decide)
      (by simp [I,n]) (by simp [I,n]) (by simp [I,n]) four full v vl bad
    simpa [I,n] using z
  rcases cut with ⟨z,zr,zl⟩|⟨w,hw,one|two⟩
  · have hit := RankSixTwentyTwo.five_image M a e c entry v bad
    obtain ⟨w,hw,b⟩ := MixedFiveFour.reset M hs (by omega) _ hit z (by omega)
    simp [n] at b
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

/-- A terminal with at most thirteen states leaves one step for entry
from any fourteen-state table. -/
theorem terminal (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q≤13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤168 := by
  classical
  have ge : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases four : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)
  swap
  · push Not at four
    obtain ⟨v,vl,bad⟩ := four
    have hit := RankSixTwentyTwo.five_image M a e c entry v bad
    obtain ⟨w,hw,b⟩ := SixPrice.reset M hs a rank _ hit
    simp at b
    exact ⟨w,hw,by omega⟩
  obtain ⟨p,pl,loss⟩ := short_fiber_collision M hs c onto e (by decide)
  have len : p.length≤8 := by simp [I] at pl;omega
  have full := full_orbit M reach a e c ei entry 4 (by omega) four
  have chain := ThreePoolGrowth.no_chain M reach a e c ei entry 3 4 (by decide) (by omega) four
  obtain ⟨w,hw,b⟩ := OddRoute.bound M hs a e c entry _ rfl ge 3 4 (by decide) chain full p loss
  exact ⟨w,hw,by omega⟩

end Fourteen

namespace Fourteen
open Finset SixReturnMotion PoolBalls
theorem strong {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=14) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤169 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases four : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)
  · exact afterFour M hs a n reach e c ei onto entry four
  push Not at four
  obtain ⟨v,vl,bad⟩ := four
  exact Window14.bound M hs a rank n reach e c ei onto entry v vl bad

end Fourteen

end LongReturns

namespace RankSixFromFourteen
open Finset LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem square {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6) (lower : 14≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases high : 15≤Fintype.card Q
  · exact _root_.RankSixFromFifteen.square M hs a rank high
  have n : Fintype.card Q=14 := by omega
  have easy : 11*Fintype.card Q+1≤(Fintype.card Q-1)^2 := by norm_num [n]
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases six : (univ.image (fun q => M.step q a)).card=6
    · exact by rw [n];exact Fourteen.strong M hs a six n connected
    obtain ⟨w,hw,b⟩ := five_word_cost M hs (by omega) [a] (by change (univ.image (fun q => M.step q a)).card≤5;omega)
    simp only [List.length_singleton] at b
    exact ⟨w,hw,by omega⟩
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply connected
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun q => M.step q a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤6 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases six : U.card=6
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by change F.card≤_;rw [count,six];exact rank)
    have enter (q : Q) : M.step q a∈D := by
      have mem : M.step q a∈F := mem_image_of_mem _ (mem_univ q)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length+1≤(Fintype.card Q-1)^2 := by
      obtain ⟨w,hw,b⟩ := Fourteen.terminal R syncD a six (by omega) reachD
      exact ⟨w,hw,by norm_num [n];omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun q => ?_⟩,by simpa using b⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step q a,enter q⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧ 1+6*(Fintype.card Q-D.card)+w.length≤(Fintype.card Q-1)^2 := by
    by_cases ge : 5≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := five_word_cost R syncD ge [a] (by change U.card≤5;omega)
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤16 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤4 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 6 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩


theorem residual : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro thirteen
  apply _root_.RankSixFromFifteen.residual thirteen
  intro α Q inst dec M n hs reach _ _ _ a rank _ _ _
  exact square M hs a rank.le (by omega)

#print axioms square
#print axioms residual
end RankSixFromFourteen
