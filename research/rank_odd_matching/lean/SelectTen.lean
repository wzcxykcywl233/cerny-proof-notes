import TwoWords

/-! A scalar witness on the larger image eliminates exceptional images
of full first rank in one more affine-span step. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectWeighted (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ) (pos : 0<k)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (U : Finset Q) (sub : (univ.image (fun q => M.evalFrom q b))⊆U)
    (P : Finset Q→Prop) (f : Q→ℚ) (nz : ∀ z,f z≠0)
    (ok : ∀ X : Finset Q,X⊆U → X.card=k → P X → ∑ z∈X,f z=0) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬((univ.image (fun q => M.evalFrom q w)).card=k ∧
        P (univ.image (fun q => M.evalFrom q w))) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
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
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  exact ok _ inside bad.1 bad.2

theorem twoWide (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B)
    (exist : ∀ (R : Q→Q→Prop), (∀ i j,R i j → R j i) → (∀ i,R i i) →
      (∀ Y : Finset Q, CommonCore.Independent R Y → Y.card≤k) →
      ∀ U : Finset Q, U.card=2*k+4 → ∃ f : Q→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset Q,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  have cap : ∀ Y : Finset Q, Independent R Y → Y.card≤k:=upper M k B price
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨f,nz,ok⟩:=exist R sym refl cap U uc
  obtain ⟨w,wl,small,good⟩:=selectWeighted M hs (2*k+1) (by omega)
    u b ru U sub (Miss R k) f nz ok
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) := by
    intro avoid
    exact good ⟨(regular R sym refl k (by omega) _ pos small (fun X _ => cap X) avoid).1,avoid⟩
  exact SplitWindow.relax (testEdge M hs k B (by omega) w hit) (by omega)

#print axioms selectWeighted
#print axioms twoWide
end LongReturns.Seven56
