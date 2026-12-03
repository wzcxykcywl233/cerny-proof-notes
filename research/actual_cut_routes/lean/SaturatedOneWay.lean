import SaturatedSingle
import SaturatedSources

/-! In a strongly connected physical machine, one-sided conflicts already
force strong connectivity of the full directed seed orbit, without any
transitivity assumption on the cheap control group. -/
namespace SaturatedOneWay
open Finset DirectedComponents DirectedPlateau SaturatedRows SaturatedLayers SaturatedPhysical SaturatedRaw SaturatedEdge SaturatedSources SaturatedSeparation SaturatedShortCut SaturatedDirected
variable {Q I A : Type*} [Fintype Q] [Fintype I] [DecidableEq I]

theorem strong (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (base : Function.Bijective (c ∘ e)) (P : Package M e c d)
    (physical : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y)
    (oneWay : ∀ q : Q,∀ b : A,c (M.step q b)=c (M.step (seed e c base (c q)) b) ∨
      ∃ on : active M c b,c (M.step (seed e c base (c q)) b)=P.miss b on ∧ c (M.step q b)=P.dup b on) :
    Strong (anywhere (generator M e c) (seeds M P)) := by
  classical
  let g:=generator M e c
  let E:=seeds M P
  let R:=anywhere g E
  have pi:=injective M e c d dp short
  have mv (a : Option A) (x y : I) : R.path (g a x) (g a y) ↔ R.path x y := by
    apply iffMap (fun z : I×I => (g a z.1,g a z.2)) _ (fun z => R.path z.1 z.2) (fun z h => travel g E a _ _ h) (x,y)
    exact fun z k h => Prod.ext (pi a (congrArg Prod.fst h)) (pi a (congrArg Prod.snd h))
  have move (a : Option A) (x : I) : sink R (g a x) ↔ sink R x := by
    apply iffMap (g a) (pi a) (sink R) _ x
    intro i si j path;obtain ⟨k,rfl⟩:=(Finite.injective_iff_surjective.mp (pi a)) j
    exact (mv a k i).mpr (si _ ((mv a i k).mp path))
  have edge (a : A) (h : active M c a) : R.path (P.miss a h) (P.dup a h) := Relation.ReflTransGen.single
    ⟨_,_,⟨a,h,rfl,rfl⟩,[],trivial,rfl,rfl⟩
  have keep (q : Q) (hq : sink R (c q)) (a : A) : sink R (c (M.step q a)) := by
    let i:=(Equiv.ofBijective (c ∘ e) base).symm (c q)
    have ci : g none i=c q := (Equiv.ofBijective (c ∘ e) base).apply_symm_apply (c q)
    have normal:= (move (some a) i).mpr ((move none i).mp (ci ▸ hq))
    change sink R (c (M.step (seed e c base (c q)) a)) at normal
    rcases oneWay q a with same|⟨on,src,dst⟩
    · exact same ▸ normal
    · rw [dst];rw [src] at normal
      exact transfer R ((same R _ _).mpr ⟨edge a on,normal _ (edge a on)⟩) normal
  have allSink (i : I) : sink R i := by
    obtain ⟨j,_,sj⟩:=terminal R i
    obtain ⟨x,hx⟩:=onto j;obtain ⟨y,hy⟩:=onto i
    obtain ⟨w,hit⟩:=physical x y
    have forwards (w : List A) (q : Q) (hq : sink R (c q)) : sink R (c (M.evalFrom q w)) := by
      induction w generalizing q with
      | nil => exact hq
      | cons a w ih => exact ih _ (keep q hq a)
    simpa only [hit,hy] using forwards w x (hx ▸ sj)
  have bothWays (a : Option A) (x y : I) : (both R).r (g a x) (g a y) ↔ (both R).r x y :=
    and_congr (mv a x y) (mv a y x)
  have whole:=P.connected (both R) (bothWays none) (fun a => bothWays (some a))
    (fun a h => ⟨edge a h,allSink _ _ (edge a h)⟩)
  exact fun x y => (whole x y).1

theorem viaAnchor (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-Fintype.card I)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) (base : Function.Bijective (c ∘ e))
    (P : Package M e c d) (physical : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y)
    (a : A) (on : active M c a)
    (noReverse : ¬∃ q : Q,c (M.step q a)=P.miss a on ∧ c (M.step (seed e c base (c q)) a)=P.dup a on) :
    Strong (anywhere (generator M e c) (seeds M P)) := by
  apply strong M e c onto d dp short base P physical
  intro q b;let s:=seed e c base (c q)
  have same : c q=c s := (seeded e c base _).symm
  rcases signs M e c onto d dp dim short late P a on q s same with all|pos|neg
  · exact Or.inl (all b)
  · by_cases bOn : active M c b
    · exact Or.inr ⟨bOn,(pos b bOn).2,(pos b bOn).1⟩
    · exact Or.inl (passive M c b bOn q s same)
  · exact (noReverse ⟨q,neg a on⟩).elim

#print axioms strong
#print axioms viaAnchor
end SaturatedOneWay
