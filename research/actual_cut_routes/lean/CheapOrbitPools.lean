import NearSources
import SaturatedShortCut

/-! A cheap permutation orbit disjoint from all raw ambiguous source
labels is physically closed. For an arbitrary synchronizing original
table, any such orbit is a single label, and at most one exists. -/
namespace CheapOrbitPools
open Finset SaturatedRows SaturatedSources SaturatedShortCut
variable {I Q A O : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

def classes (g : A → I → I) : Setoid I := Relation.EqvGen.setoid (fun i j => ∃ a,g a i=j)
abbrev Orbit (g : A → I → I) := Quotient (classes g)
def name (g : A → I → I) (i : I) : Orbit g:=Quotient.mk (classes g) i
theorem named (g : A → I → I) (a : A) (i : I) : name g (g a i)=name g i :=
  Eq.symm (Quotient.sound (Relation.EqvGen.rel i _ ⟨a,rfl⟩))

theorem regular (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (q : Q) (good : c q∉ambiguous M e c base) (a : A) : c (M.step q a)=c (M.step (seed e c base (c q)) a) := by
  classical
  by_contra bad;exact good (mem_filter.mpr ⟨mem_univ _,q,rfl,a,bad⟩)

theorem follows (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (p : A → Equiv.Perm I) (correct : ∀ a i,p a i=c (M.step (seed e c base i) a))
    (f : I → O) (stable : ∀ a i,f (p a i)=f i) (o : O)
    (clean : ∀ i,f i=o → i∉ambiguous M e c base) :
    ∀ u : List A,∃ h : Equiv.Perm I,∀ q : Q,f (c q)=o → c (M.evalFrom q u)=h (c q) ∧ f (c (M.evalFrom q u))=o := by
  intro u;induction u with
  | nil => exact ⟨Equiv.refl _,fun q hi => ⟨rfl,hi⟩⟩
  | cons a u ih =>
    obtain ⟨h,ok⟩:=ih;refine ⟨(p a).trans h,?_⟩
    intro q hi
    have eq:=(regular M e c base q (clean _ hi) a).trans (correct a _).symm
    have next:=ok (M.step q a) (by rw [eq,stable,hi])
    exact ⟨next.1.trans (congrArg h eq),next.2⟩

theorem singleton (M : DFA A Q) (hs : M.IsSynchronizing) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (base : Function.Bijective (c ∘ e)) (p : A → Equiv.Perm I) (cp : ∀ a i,p a i=c (M.step (seed e c base i) a))
    (f : I → O) (stable : ∀ a i,f (p a i)=f i) (o : O) (clean : ∀ i,f i=o → i∉ambiguous M e c base)
    (i j : I) (io : f i=o) (jo : f j=o) : i=j := by
  obtain ⟨u,z,rst⟩:=hs;obtain ⟨q,rfl⟩:=onto i;obtain ⟨x,rfl⟩:=onto j
  obtain ⟨h,all⟩:=follows M e c base p cp f stable o clean u
  apply h.injective
  simpa only [←(all q io).1,←(all x jo).1,rst]

variable [Fintype O] [DecidableEq O]

theorem count (M : DFA A Q) (hs : M.IsSynchronizing) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (base : Function.Bijective (c ∘ e)) (p : A → Equiv.Perm I) (cp : ∀ a i,p a i=c (M.step (seed e c base i) a))
    (f : I → O) (all : Function.Surjective f) (stable : ∀ a i,f (p a i)=f i) :
    Fintype.card O≤(ambiguous M e c base).card+1 := by
  classical
  let J:=ambiguous M e c base
  obtain ⟨u,z,reset⟩:=hs
  have cover : univ⊆insert (f (c z)) (J.image f) := by
    intro o _
    by_cases mem : o∈J.image f
    · exact mem_insert_of_mem mem
    · have clean (i : I) (fi : f i=o) : i∉J := fun hi => mem (mem_image.mpr ⟨i,hi,fi⟩)
      obtain ⟨i,oi⟩:=all o;obtain ⟨q,rfl⟩:=onto i
      obtain ⟨_,close⟩:=follows M e c base p cp f stable o clean u
      have eq:=(close q oi).2;rw [reset] at eq;exact mem_insert.mpr (Or.inl eq.symm)
  have cap:=card_le_card cover
  have one:=card_insert_le (f (c z)) (J.image f);have cut : (J.image f).card≤J.card:=card_image_le
  rw [card_univ] at cap;change Fintype.card O≤J.card+1;omega

theorem strongly (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (base : Function.Bijective (c ∘ e)) (p : A → Equiv.Perm I) (cp : ∀ a i,p a i=c (M.step (seed e c base i) a))
    (f : I → O) (all : Function.Surjective f) (stable : ∀ a i,f (p a i)=f i)
    (sc : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y) (many : 2≤Fintype.card O) :
    Fintype.card O≤(ambiguous M e c base).card := by
  classical
  let J:=ambiguous M e c base
  have cover : univ⊆J.image f := by
    intro o _;by_contra no
    have clean (i : I) (fi : f i=o) : i∉J := fun hi => no (mem_image.mpr ⟨i,hi,fi⟩)
    have nt : Nontrivial O:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨t,ne⟩:=exists_ne o
    obtain ⟨x,ox⟩:=(all.comp onto) o;obtain ⟨y,oy⟩:=(all.comp onto) t
    obtain ⟨w,hit⟩:=sc x y;obtain ⟨_,last⟩:=follows M e c base p cp f stable o clean w
    have endpt:=(last x ox).2;rw [hit] at endpt;exact ne (oy.symm.trans endpt)
  have cap:=card_le_card cover;rw [card_univ] at cap;exact cap.trans card_image_le

theorem preserves (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (singles : ∀ a : A,Function.Bijective (ret M e c [a])) (a : A) (i : I) :
    name (generator M e c) (control M e c base a (singles a) i)=name (generator M e c) i := by
  let j:=(Equiv.ofBijective (c ∘ e) base).symm i
  have first:=named (generator M e c) (some a) j
  have last:=named (generator M e c) none j
  have eq : generator M e c none j=i := (Equiv.ofBijective (c ∘ e) base).apply_symm_apply i
  rw [eq] at last
  exact first.trans last.symm

#print axioms singleton
#print axioms count
#print axioms strongly
end CheapOrbitPools
