import SaturatedQuotient

/-! From an original DFA and a real rank-r original word, construct the
actual length-e middle, actual oriented gates and the weak connectivity
certificate of their full cheap permutation orbit. -/
namespace SaturatedRaw
open Finset SaturatedRows SaturatedPhysical SaturatedEdge
variable {I Q α : Type*} [Fintype Q] [Fintype I] [DecidableEq I]

structure Package (M : DFA α Q) (e : I → Q) (c : Q → I) (d : ℕ) where
  middle : List α
  length : middle.length=d
  transversal : Function.Bijective (ret M e c middle)
  miss : (a : α) → active M c a → I
  dup : (a : α) → active M c a → I
  gate : ∀ a h,Direction (ret M e c (middle++[a])) (miss a h) (dup a h)
  confines : ∀ a h,Confines c (fun q => c (M.step q a)) (miss a h) (dup a h)
  connected : ∀ rel : Setoid I,
    (∀ i j,rel.r (c (e i)) (c (e j)) ↔ rel.r i j) →
    (∀ a i j,rel.r (ret M e c [a] i) (ret M e c [a] j) ↔ rel.r i j) →
    (∀ a h,rel.r (miss a h) (dup a h)) → ∀ i j,rel.r i j

theorem build (M : DFA α Q) (hs : M.IsSynchronizing) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (r2 : 2≤Fintype.card I) (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w)) :
    Nonempty (Package M e c d) := by
  classical
  have non : Nontrivial I:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,xy⟩:=exists_pair_ne I
  obtain ⟨v,z,reset⟩:=hs
  have bad : ¬Function.Injective (ret M e c v) := by
    intro inj;apply xy;apply inj;simp only [ret,row,reset]
  obtain ⟨u,ul,tr,all⟩:=commonEdge M e c onto d dp dim short ⟨v,bad⟩
  choose miss dup gate confines using all
  have base : Function.Bijective (c ∘ e) := (Finite.injective_iff_bijective).mp (short [] (by simp))
  exact ⟨⟨u,ul,tr,miss,dup,gate,confines,SaturatedQuotient.weak M ⟨v,z,reset⟩ e c onto base miss dup confines⟩⟩

variable [DecidableEq Q]
def img (M : DFA α Q) (v : List α) := univ.image (fun q => M.evalFrom q v)
abbrev Core (M : DFA α Q) (v : List α) := ↥(img M v)
def label (M : DFA α Q) (v : List α) (q : Q) : Core M v := ⟨M.evalFrom q v,mem_image_of_mem _ (mem_univ q)⟩
theorem onto (M : DFA α Q) (v : List α) : Function.Surjective (label M v) := by
  rintro ⟨i,hi⟩;obtain ⟨q,_,e⟩:=mem_image.mp hi;exact ⟨q,Subtype.ext e⟩
theorem returns (M : DFA α Q) (v w : List α) (i : Core M v) :
    (ret M Subtype.val (label M v) w i).val=M.evalFrom i.val (w++v) := by simp [ret,row,label,DFA.evalFrom_of_append]

theorem raw (M : DFA α Q) (hs : M.IsSynchronizing) (v : List α) (d : ℕ)
    (r2 : 2≤(img M v).card) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List α,w.length≤d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v))) :
    Nonempty (Package M Subtype.val (label M v) d) := by
  apply build M hs Subtype.val _ (onto M v) (by simpa only [Fintype.card_coe] using r2) d dp
    (by simpa only [Fintype.card_coe] using dim)
  intro w wl i j eq;apply short w wl
  exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))

theorem literal (M : DFA α Q) (v : List α) (d : ℕ) (P : Package M Subtype.val (label M v) d)
    (a : α) (h : active M (label M v) a) (S : Finset (Core M v)) (ins : P.dup a h∈S) (out : P.miss a h∉S) :
    ∃ u : List α,u.length=d+1+v.length ∧
      (univ.filter (fun i : Core M v => ∃ j∈S,M.evalFrom i.val u=j.val)).card=S.card+1 := by
  classical
  refine ⟨(P.middle++[a])++v,by simp [P.length];omega,?_⟩
  have eq : (univ.filter (fun i : Core M v => ∃ j∈S,M.evalFrom i.val ((P.middle++[a])++v)=j.val))=
      univ.filter (fun i : Core M v => ret M Subtype.val (label M v) (P.middle++[a]) i∈S) := by
    ext i;simp only [mem_filter,mem_univ,true_and,←returns]
    constructor
    · rintro ⟨j,hj,e⟩
      have sub := Subtype.ext e
      exact sub ▸ hj
    · intro mem;exact ⟨_,mem,rfl⟩
  rw [eq];exact gain _ _ _ (P.gate a h) S ins out

#print axioms build
#print axioms raw
#print axioms literal
end SaturatedRaw
