import TransversalNine
import ScalarStep

/-! After a word of odd rank k, resolve the regular obstruction by a
word of rank at most k+2 and at most n-1 additional letters. -/
namespace LongReturns.Seven56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectShape (M : DFA α Q) (hs : M.IsSynchronizing)
    (k d : ℕ) (lo : 3≤k) (odd : k%2=1) (ge : k+2≤Fintype.card Q)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤k+2)
    (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬Shape R k d (univ.image (fun q => M.evalFrom q w)) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨V,ok⟩:=transversal R sym refl k d odd U uc
  let f (z : Q) : ℚ:=(if z∈V then (k:ℚ) else 0)-1
  have nz (z : Q) : f z≠0 := by
    have big : (3:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  let idx : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,fail⟩:=CommonCore.breakCount k (by omega) M hs
    (fun z => f (M.evalFrom z b)) (fun i => (idx i).val) (fun z => nz _)
  let g (i : Fin k) := M.evalFrom (M.evalFrom (idx i).val v) b
  let Z := univ.image g
  have image : (univ.image (fun q => M.evalFrom q (u++v++b)))=Z := by
    ext z
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩:=mem_image.mp h
      let y : Y := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
      refine mem_image.mpr ⟨idx.symm y,mem_univ _,?_⟩
      simp [g,y,DFA.evalFrom_of_append]
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      obtain ⟨q,_,hq⟩:=mem_image.mp (idx i).property
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [g,DFA.evalFrom_of_append,hq]
  have small : Z.card≤k:=card_image_le.trans (by simp)
  refine ⟨u++v++b,by simp only [List.length_append];omega,by rw [image];exact small,?_⟩
  rw [image]
  intro bad
  have inside : Z⊆U := by
    intro z h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact sub (mem_image_of_mem _ (mem_univ _))
  have one:=ok Z inside bad
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  have same : Z.filter (fun z => z∈V)=Z∩V := by ext z;simp
  simp only [f,sum_sub_distrib,←sum_filter,same,sum_const,one,bad.1,nsmul_eq_mul]
  ring

theorem selectNine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (u7 u9 : List α) (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) :
    ∃ w : List α,w.length≤u7.length+u9.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤7 ∧
      ¬Bad R (univ.image (fun q => M.evalFrom q w)) :=
  selectShape M hs 7 3 (by decide) (by decide) ge u7 u9 r7 r9 R sym refl

#print axioms selectShape
#print axioms selectNine
end LongReturns.Seven56
