import TransversalTail
import ChromaticFivePalette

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

theorem tower [Fintype Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 5 → Q) (ei : Function.Injective e) (v : List α) (c : Q → Fin 5)
    (onto : Function.Surjective c) (entry : ∀ q,M.evalFrom q v=e (c q)) (hn : 5 ≤ Fintype.card Q) :
    PairIn M 5 (v.length+Fintype.card Q-4) ∧
    PairIn M 4 (2*v.length+2*Fintype.card Q-7) ∧
    PairIn M 3 (3*v.length+3*Fintype.card Q-9) := by
  have h1 := step M hs e v c onto entry 5 (by decide) id Function.surjective_id 0
    (fun i j eq => by change i=j at eq;subst j;exact Cheap.refl _ _ _)
  rw [show v.length+(Fintype.card Q-5+1)+0=v.length+Fintype.card Q-4 by omega] at h1
  obtain ⟨p,sur,cp⟩ := colorFour M e ei _ h1
  have h2 := step M hs e v c onto entry 4 (by decide) p sur _ cp
  rw [show v.length+(Fintype.card Q-4+1)+(v.length+Fintype.card Q-4)=2*v.length+2*Fintype.card Q-7 by omega] at h2
  obtain ⟨q,full,cq⟩ := colorThree M e ei _ h2
  have h3 := step M hs e v c onto entry 3 (by decide) q full _ cq
  rw [show v.length+(Fintype.card Q-3+1)+(2*v.length+2*Fintype.card Q-7)=3*v.length+3*Fintype.card Q-9 by omega] at h3
  exact ⟨h1,h2,h3⟩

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

theorem rankTwoOfTower [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hn : 5 ≤ Fintype.card Q)
    (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
    (a : PairIn M 5 (v.length+Fintype.card Q-4))
    (b : PairIn M 4 (2*v.length+2*Fintype.card Q-7))
    (c : PairIn M 3 (3*v.length+3*Fintype.card Q-9)) :
    ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card ≤ 2 ∧
      u.length ≤ 7*v.length+6*Fintype.card Q-20 := by
  obtain ⟨u,ul,hu⟩ := drop M 5 _ a _ hv
  obtain ⟨w,wl,hw⟩ := drop M 4 _ b _ hu
  obtain ⟨z,zl,hz⟩ := drop M 3 _ c _ hw
  exact ⟨v++u++w++z,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz,
    by simp only [List.length_append];omega⟩

theorem rankTwo [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : 5 ≤ Fintype.card Q) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card ≤ 2 ∧
      u.length ≤ 7*v.length+6*Fintype.card Q-20 := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  by_cases early : S.card ≤ 4
  · obtain ⟨u,hu,ul⟩ := rank_two_prefix M hs hn v early
    exact ⟨u,hu,by omega⟩
  have card : S.card=5 := by change S.card ≤ 5 at hv;omega
  let ix : S ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])
  let e (i : Fin 5) : Q := (ix.symm i).val
  let c (q : Q) := ix ⟨M.evalFrom q v,mem_image_of_mem _ (mem_univ _)⟩
  have ei : Function.Injective e := fun _ _ h => ix.symm.injective (Subtype.ext h)
  have entry (q : Q) : M.evalFrom q v=e (c q) := by simp [e,c]
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  obtain ⟨a,b,d⟩ := tower M hs e ei v c onto entry hn
  exact rankTwoOfTower M hn v hv a b d

theorem priced [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : 5 ≤ Fintype.card Q) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤
      8*v.length+7*Fintype.card Q-24+TransversalTail.extremal (Fintype.card Q) 4 := by
  obtain ⟨u,hu,ul⟩ := rankTwo M hs hn v hv
  obtain ⟨z,zl,stop⟩ := TransversalTail.pair M hs v 5 (by decide) hv _ hu
  exact ⟨u++z,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using stop),
    by simp only [List.length_append];change z.length ≤ v.length+(Fintype.card Q-5+1)+TransversalTail.extremal (Fintype.card Q) 4 at zl;omega⟩

theorem hundred [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : Fintype.card Q=100) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
    (vl : v.length ≤ 671) : ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ 9801 := by
  obtain ⟨w,hw,wl⟩ := priced M hs (by omega) v hv
  have n : TransversalTail.extremal 100 4=3750 := by decide
  rw [hn,n] at wl
  exact ⟨w,hw,by omega⟩

#print axioms tower
#print axioms rankTwo
#print axioms priced
#print axioms hundred
end ChromaticFive
