import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

import Mathlib

set_option maxHeartbeats 4000000

set_option maxRecDepth 10000


namespace ChromaticFivePalette
open Finset

abbrev I := Fin 5
def mate (a b i j : I) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (a b i j : I) : Decidable (mate a b i j) := by unfold mate;infer_instance
def one (a b i : I) := if i=b then a else i
def two (a b c d i : I) := if i=b then a else if i=d then c else i

theorem one_ok (a b : I) (h : a≠b) :
    (univ.image (one a b)).card=4 ∧
    ∀ i j,one a b i=one a b j → i=j ∨ mate a b i j := by
  revert a b;decide

theorem two_ok (a b c d : I) (ab : a≠b) (ad : a≠d)
    (cb : c≠b) (cd : c≠d) (bd : b≠d) :
    (univ.image (two a b c d)).card=3 ∧
    ∀ i j,two a b c d i=two a b c d j →
      i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  revert a b c d
  set_option maxRecDepth 100000 in decide

end ChromaticFivePalette


/-! Three successive physical compression budgets induced by one five-point word. -/
namespace ChromaticFive
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {α Q : Type*}

def Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
  ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

def PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
  ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

theorem Cheap.refl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

theorem Cheap.symm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
  obtain ⟨u,ul,eq⟩ := h
  exact ⟨u,ul,eq.symm⟩

theorem step [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 5 → Q) (v : List α) (c : Q → Fin 5) (onto : Function.Surjective c)
    (entry : ∀ q,M.evalFrom q v=e (c q)) (k : ℕ) (hk : 2 ≤ k)
    (col : Fin 5 → Fin k) (sur : Function.Surjective col) (B : ℕ)
    (merge : ∀ i j,col i=col j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  intro s _
  obtain ⟨u,ul,bad⟩ := short_fiber_collision M hs (col ∘ c) (sur.comp onto) s (by simpa)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := merge _ _ eq
  refine ⟨i,j,diff,u++v++z,by simp only [List.length_append];simp at ul;omega,?_⟩
  simpa only [DFA.evalFrom_of_append,entry] using hit

private theorem pack (M : DFA α Q) (e : Fin 5 → Q) (p : Fin 5 → Fin 5) (k B : ℕ)
    (size : (univ.image p).card=k)
    (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    ∃ c : Fin 5 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  classical
  let P := univ.image p
  let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
  let pick (i : Fin 5) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
  intro y
  obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
  have eq : pick i=ix.symm y := Subtype.ext hi
  exact ⟨i,by simp [eq]⟩

private theorem flip {M : DFA α Q} {B : ℕ} {e : Fin 5 → Q} {a b i j : Fin 5}
    (edge : Cheap M B (e a) (e b)) (matchEdge : ChromaticFivePalette.mate a b i j) :
    Cheap M B (e i) (e j) := by
  rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

theorem colorFour (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 5 B) :
    ∃ c : Fin 5 → Fin 4,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
  obtain ⟨a,b,ab,edge⟩ := hit e ei
  obtain ⟨card,classes⟩ := ChromaticFivePalette.one_ok a b ab
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|pair
  · exact Cheap.refl _ _ _
  · exact flip edge pair

private theorem twoColors (M : DFA α Q) (e : Fin 5 → Q) (B : ℕ) (a b c d : Fin 5)
    (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
    (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
    (together : a=c → Cheap M B (e b) (e d)) :
    ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  obtain ⟨card,classes⟩ := ChromaticFivePalette.two_ok a b c d ab ad cb cd bd
  apply pack M e _ _ B card
  intro i j eq
  rcases classes i j eq with rfl|p|p|⟨same,p⟩
  · exact Cheap.refl _ _ _
  · exact flip first p
  · exact flip second p
  · exact flip (together same) p

theorem colorThree (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
    (hit : PairIn M 4 B) :
    ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
  have away (x : Fin 5) : ∃ a b : Fin 5,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
    obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
    exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
      Fin.succAbove_ne x j,edge⟩
  obtain ⟨a,b,ab,_,_,first⟩ := away 0
  obtain ⟨c,d,cd,ca,da,second⟩ := away a
  by_cases sep : c≠b ∧ d≠b
  · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
  have join (a b c d : Fin 5) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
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

theorem drop [DecidableEq Q] (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
    (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
      (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
  classical
  by_cases small : T.card<k
  · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
  have sz : T.card=k := by omega
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
    (fun _ _ h => ix.symm.injective (Subtype.ext h))
  refine ⟨u,ul,?_⟩
  let a (x : Q) := M.evalFrom x u
  have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
    diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
  change (T.image a).card ≤ k-1
  omega


end ChromaticFive


/-! Colour the hard pairs on any four labels after every triple has an easy pair. -/
namespace FourPalette
def edge (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i=j then true else
  let lo := min i.val j.val
  let hi := max i.val j.val
  b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
     else if lo=1 then (if hi=2 then 3 else 4) else 5)
def noTri (b : Fin 6 → Bool) : Prop :=
  ∀ i j k : Fin 4,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true
def covers (b : Fin 6 → Bool) (p : Fin 4 → Fin 2) : Prop :=
  ∀ i j,p i=p j → edge b i j=true

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem paint (b : Fin 6→Bool) (h : noTri b) : ∃ p : Fin 4→Fin 2,covers b p := by
  revert b
  unfold noTri covers
  decide +kernel
end FourPalette


/-! Two colors suffice on four physical labels once every triple has a cheap pair. -/
namespace FourPhysical
open ChromaticFive Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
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

theorem color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
    ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
  classical
  let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
  let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
  have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
    ⟨Cheap.symm,Cheap.symm⟩
  have eqv (i j : Fin 4) : FourPalette.edge b i j=true ↔ Cheap M B (e i) (e j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (Cheap.refl _ _ _)
            | simpa [FourPalette.edge,b,bit] using sym _ _

  have ok : FourPalette.noTri b := by
    intro i j k
    simpa only [eqv] using everyThree M h (e i) (e j) (e k)
  obtain ⟨p,hp⟩ := FourPalette.paint b ok
  exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩
end FourPhysical


/-! A linear physical cost after reaching four labels from a five-point entry. -/
namespace ChromaticFourTail
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
private theorem labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

theorem step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
    (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
    (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  classical
  intro s _
  have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
      ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
    by_cases full : Function.Surjective (p ∘ c)
    · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
    · refine ⟨[],by simp,?_⟩
      intro inj
      apply full
      intro y
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
      exact ⟨s x,by simpa using hx⟩
  obtain ⟨u,ul,bad⟩ := collision
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := easy _ _ eq
  exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
    by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

end ChromaticFourTail


/-! Combine arbitrary four- and five-point entrances, reusing the shorter
one when only three colors are needed.  Both words refer to the original
table.  There is no prefix or factorization relation between them. -/
namespace MixedFiveFour
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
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

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 5≤Fintype.card Q)
    (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
    (z : List α) (hz : (univ.image (fun q => M.evalFrom q z)).card ≤ 4) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5*z.length+2*v.length+6*Fintype.card Q-14 := by
  classical
  obtain ⟨f,_,g,ent4⟩ := label M z 4 (by omega) hz
  obtain ⟨e,ei,c,ent5⟩ := label M v 5 hn hv
  have four := ChromaticFourTail.step M hs (k:=4) (by decide) f z g ent4 id 0
    (fun i j eq => by change i=j at eq;subst j;exact Cheap.refl _ _ _)
  obtain ⟨p,_,cp⟩ := colorThree M e ei _ four
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e v c ent5 p _ cp
  obtain ⟨q,cq⟩ := FourPhysical.color M three f
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) f z g ent4 q _ cq
  obtain ⟨u,ul,hu⟩ := drop M 4 _ four _ hz
  obtain ⟨x,xl,hx⟩ := drop M 3 _ three _ hu
  obtain ⟨y,yl,hy⟩ := drop M 2 _ two _ hx
  refine ⟨z++u++x++y,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hy),?_⟩
  simp only [List.length_append]
  omega

#print axioms reset
end MixedFiveFour
