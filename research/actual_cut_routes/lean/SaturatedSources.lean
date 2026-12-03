import SaturatedRaw
import SaturatedSigns

/-! Every ambiguous source belongs to one of two globally identified colour
classes. An active letter chosen once detects the ambiguity of every other
active original letter on every pair of physical states in the same fibre. -/
namespace SaturatedSources
open Finset Module SaturatedRows SaturatedLayers SaturatedPencil SaturatedEdge SaturatedPhysical SaturatedSigns SaturatedRaw
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

noncomputable def seed (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e)) (i : I) :=
  e ((Equiv.ofBijective (c ∘ e) base).symm i)

theorem seeded (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e)) (i : I) :
    c (seed e c base i)=i := (Equiv.ofBijective (c ∘ e) base).apply_symm_apply i

noncomputable def control (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (a : A) (single : Function.Bijective (ret M e c [a])) : Equiv.Perm I :=
  (Equiv.ofBijective (c ∘ e) base).symm.trans (Equiv.ofBijective _ single)

theorem correct (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (a : A) (single : Function.Bijective (ret M e c [a])) (i : I) :
    control M e c base a single i=c (M.step (seed e c base i) a) := rfl

theorem hasActive (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d) (r2 : 2≤Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w)) (P : Package M e c d) :
    ∃ a : A,active M c a := by
  classical
  by_contra! all
  have non : Nontrivial I:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,xy⟩:=exists_pair_ne I
  apply xy
  apply P.connected (⊥ : Setoid I)
  · intro i j
    change c (e i)=c (e j) ↔ i=j
    exact (show Function.Injective (c ∘ e) from short [] (by simp)).eq_iff
  · intro a i j;exact (short [a] (by simp;omega)).eq_iff
  · exact fun a h => (all a h).elim

theorem first (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w)) (P : Package M e c d)
    (a : A) (h : active M c a) : diff M e P.middle∉level M e (d-1) := by
  intro old
  have z:=previous M e c d dp short a old
  change test M c a (diff M e P.middle)=0 at z
  rw [output M e c P.middle a (short _ (by simp;omega)) _ _ (P.gate a h)] at z
  exact different (P.gate a h).1.symm z

theorem signs (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (P : Package M e c d)
    (anchor : A) (on : active M c anchor) (q z : Q) (same : c q=c z) :
    (∀ a : A,c (M.step q a)=c (M.step z a)) ∨
    (∀ a,∀ h : active M c a,c (M.step q a)=P.dup a h ∧ c (M.step z a)=P.miss a h) ∨
    (∀ a,∀ h : active M c a,c (M.step q a)=P.miss a h ∧ c (M.step z a)=P.dup a h) := by
  obtain ⟨s,all⟩:=normalized M e c onto d dp dim short late P.middle P.length
    (first M e c d dp short P anchor on) q z same
  have phases (a : A) (h : active M c a) := by
    have eq:=all a
    rw [map_sub,push_atom,push_atom,output M e c P.middle a (short _ (by simp;omega)) _ _ (P.gate a h)] at eq
    exact signed _ _ _ _ (P.gate a h).1 s eq
  rcases phases anchor on with ⟨sz,_⟩|⟨sp,_⟩|⟨sn,_⟩
  · left;intro a;by_cases act : active M c a
    · rcases phases a act with h|h|h
      · exact h.2
      · exfalso;linarith [h.1]
      · exfalso;linarith [h.1]
    · exact passive M c a act q z same
  · right;left;intro a h
    rcases phases a h with z|p|n
    · exfalso;linarith [z.1]
    · exact p.2
    · exfalso;linarith [n.1]
  · right;right;intro a h
    rcases phases a h with z|p|n
    · exfalso;linarith [z.1]
    · exfalso;linarith [p.1]
    · exact n.2

noncomputable def ambiguous (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e)) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ q : Q,c q=i ∧ ∃ b : A,c (M.step q b)≠c (M.step (seed e c base i) b))

theorem two (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (P : Package M e c d)
    (base : Function.Bijective (c ∘ e)) (a : A) (on : active M c a) :
    (ambiguous M e c base).card≤2 := by
  classical
  let p:=control M e c base a ((Finite.injective_iff_bijective).mp (short _ (by simp;omega)))
  let E : Finset I:={p.symm (P.miss a on),p.symm (P.dup a on)}
  have contained : ambiguous M e c base⊆E := by
    intro i hi
    obtain ⟨q,color,b,bad⟩:= (mem_filter.mp hi).2
    have z:=seeded e c base i
    rcases signs M e c onto d dp dim short late P a on q (seed e c base i) (color.trans z.symm) with no|pos|neg
    · exact (bad (no b)).elim
    · have eq : p i=P.miss a on := (pos a on).2
      exact mem_insert.mpr (Or.inl (p.eq_symm_apply.mpr eq))
    · have eq : p i=P.dup a on := (neg a on).2
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (p.eq_symm_apply.mpr eq)))
  exact (card_le_card contained).trans (card_le_two)

#print axioms hasActive
#print axioms signs
#print axioms two
end SaturatedSources
