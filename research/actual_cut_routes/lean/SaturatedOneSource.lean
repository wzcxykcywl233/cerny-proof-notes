import SaturatedOneWay
import SaturatedTransient

/-! All physical saturated machines with at most one exceptional source
fibre have a linear-times-rank reset, even if the cheap action is not
transitive. One forward physical discrepancy must exist at each active
letter, because its true deep section omits the predicted permutation value. -/
namespace SaturatedOneSource
open Finset DirectedComponents DirectedPlateau SaturatedRows SaturatedLayers SaturatedPhysical SaturatedRaw SaturatedEdge SaturatedSources SaturatedSeparation SaturatedShortCut SaturatedDirected
variable {Q I A : Type*} [Fintype Q] [Fintype I] [DecidableEq I]

theorem positive (M : DFA A Q) (e : I → Q) (c : Q → I) (base : Function.Bijective (c ∘ e))
    (d : ℕ) (P : Package M e c d) (a : A) (on : active M c a) (single : Function.Bijective (ret M e c [a])) :
    ∃ q : Q,c (M.step q a)=P.dup a on ∧ c (M.step (seed e c base (c q)) a)=P.miss a on := by
  classical
  let p:=control M e c base a single
  obtain ⟨i,hit⟩:=(p.surjective.comp P.transversal.surjective) (P.miss a on)
  let q:=row M e P.middle i
  have normal : c (M.step (seed e c base (c q)) a)=P.miss a on := hit
  have actual : c (M.step q a)=ret M e c (P.middle++[a]) i := by simp [ret,row,q,DFA.evalFrom_of_append]
  have no : c (M.step q a)≠P.miss a on := by
    intro eq;have pos : 0 < multiplicity (ret M e c (P.middle++[a])) (P.miss a on) :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,actual.symm.trans eq⟩⟩
    rw [(P.gate a on).2.1] at pos;omega
  have same : c q=c (seed e c base (c q)) := (seeded e c base _).symm
  have conf:=(P.confines a on q (seed e c base (c q)) same (fun eq => no (eq.trans normal))).1
  exact ⟨q,conf.resolve_left no,normal⟩

theorem one (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I) (rr : 2≤Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (P : Package M e c d)
    (physical : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y)
    (S : Finset I) (small : S.card≤1)
    (conflicts : ∀ x y : Q,∀ a : A,c x=c y → c (M.step x a)≠c (M.step y a) → c x∈S) :
    Strong (anywhere (generator M e c) (seeds M P)) := by
  classical
  let base : Function.Bijective (c ∘ e):=Finite.injective_iff_bijective.mp (short [] (by simp))
  obtain ⟨a,on⟩:=hasActive M e c d dp rr short P
  apply SaturatedOneWay.viaAnchor M e c onto d dp dim short late base P physical a on
  obtain ⟨x,actual,expected⟩:=positive M e c base d P a on (Finite.injective_iff_bijective.mp (short [a] (by simp;omega)))
  rintro ⟨y,actual',expected'⟩
  have ne:=(P.gate a on).1
  have hi:=conflicts x (seed e c base (c x)) a (seeded e c base _).symm (fun h => ne (expected.symm.trans (h.symm.trans actual)))
  have hj:=conflicts y (seed e c base (c y)) a (seeded e c base _).symm (fun h => ne (actual'.symm.trans (h.trans expected')))
  have cx : c x≠c y := by intro eq;rw [eq] at expected;exact ne (expected.symm.trans expected')
  have contradiction:=one_lt_card.mpr ⟨_,hi,_,hj,cx⟩;omega

variable [DecidableEq Q]
theorem raw (M : DFA A Q) (hs : M.IsSynchronizing) (v : List A) (d : ℕ)
    (r2 : 2≤(img M v).card) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤d → Function.Injective (fun i : Core M v => M.evalFrom i.val (w++v)))
    (S : Finset (Core M v)) (small : S.card≤1)
    (conflicts : ∀ x y : Q,∀ a : A,label M v x=label M v y →
      label M v (M.step x a)≠label M v (M.step y a) → label M v x∈S) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤v.length+((img M v).card-1)*(d+1+v.length+(2*(img M v).card-2)*(v.length+1)) := by
  classical
  let R:=Core M v
  let e : R → Q:=Subtype.val
  let c:=label M v
  have rc : Fintype.card R=(img M v).card := Fintype.card_coe _
  have physicalSize : (img M v).card≤Fintype.card Q := card_le_univ _
  by_cases physical : ∀ x y : Q,∃ u : List A,M.evalFrom x u=y
  · have ss (w : List A) (wl : w.length≤d) : Function.Injective (ret M e c w) := by
      intro i j eq;apply short w wl
      exact (returns M v w i).symm.trans ((congrArg Subtype.val eq).trans (returns M v w j))
    obtain ⟨P⟩:=SaturatedRaw.raw M hs v d r2 dp dim short
    have nt : Nontrivial R:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,ne⟩:=exists_pair_ne R;obtain ⟨u,z,reset⟩:=hs
    have fails : ¬Function.Injective (ret M e c u) := by intro f;apply ne;apply f;simp only [ret,row,reset]
    exact SaturatedSingle.fromOrbit M v d dp ss P (one M e c (onto M v) d dp (by omega) (by omega) ss ⟨u,fails⟩ P physical S small conflicts)
  · obtain ⟨w,sync,wl⟩:=SaturatedTransient.raw M hs v d r2 dp dim short physical
    have lower:=Nat.le_mul_of_pos_right (2*(img M v).card-2) (Nat.succ_pos v.length)
    change 2*(img M v).card-2≤(2*(img M v).card-2)*(v.length+1) at lower
    have enough : Fintype.card Q-1≤d+1+v.length+(2*(img M v).card-2)*(v.length+1) := by omega
    exact ⟨w,sync,wl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ enough) _)⟩

#print axioms raw
end SaturatedOneSource
