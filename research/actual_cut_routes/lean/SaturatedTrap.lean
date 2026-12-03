import SaturatedRaw
import DepthPools

/-! In a physically saturated automaton, any proper forward-invariant
set containing a global reset output consists of a single state. The
proof charges the whole surplus to its complementary fibre pool. -/
namespace SaturatedTrap
open Finset Module SaturatedRows SaturatedLayers SaturatedPencil SaturatedRaw
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

theorem covers (M : DFA A Q) (e : I → Q) (c : Q → I) (d : ℕ)
    (base : Function.Bijective (c ∘ e)) (full : level M e d=(push c).ker)
    (C : Finset Q) (initial : ∀ i,e i∈C) (closed : ∀ x∈C,∀ w : List A,M.evalFrom x w∈C) : C=univ := by
  classical
  apply eq_univ_of_forall
  intro x;by_contra out
  let ev : Row Q →ₗ[ℚ] ℚ:=Finsupp.lapply x
  have zero : level M e d≤ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    change (tally (row M e w)-tally e) x=0
    rw [Finsupp.sub_apply,read_empty (row M e w) x (fun i h => out (h ▸ (show row M e w i∈C from closed _ (initial i) w))),
      read_empty e x (fun i h => out (h ▸ initial i)),sub_self]
  obtain ⟨i,hit⟩:=base.surjective (c x)
  have same : c x=c (e i) := hit.symm
  have member:=zero (full.ge (pair_mem c same))
  change (atom x-atom (e i)) x=0 at member
  have ne : e i≠x := fun eq => out (eq ▸ initial i)
  simp [atom,Finsupp.single_apply,ne] at member


theorem singleton (M : DFA A Q) (v : List A) (d : ℕ) (dp : 0<d) (dim : d=Fintype.card Q-(img M v).card)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M (fun i : Core M v => i.val) (label M v) w))
    (full : level M (fun i : Core M v => i.val) d=(push (label M v)).ker)
    (C : Finset Q) (proper : C≠univ) (closed : ∀ x∈C,∀ w : List A,M.evalFrom x w∈C)
    (u : List A) (z : Q) (reset : ∀ q,M.evalFrom q u=z) (zin : z∈C) : ∀ q∈C,q=z := by
  classical
  let R:=Core M v
  let e : R → Q:=Subtype.val
  let c:=label M v
  let D:=C.image c
  have ri : Fintype.card R=(img M v).card := Fintype.card_coe _
  have corele : Fintype.card R≤Fintype.card Q := Fintype.card_le_of_injective e Subtype.val_injective
  have base : Function.Bijective (c ∘ e):=Finite.injective_iff_bijective.mp (short [] (by simp))
  have reps (i : R) (mem : i∈D) : e i∈C := by obtain ⟨q,qc,rfl⟩:=mem_image.mp mem;exact closed q qc v
  have dp' : D≠univ := by
    intro eq;apply proper;apply covers M e c d base full C _ closed
    intro i;exact reps i (eq ▸ mem_univ i)
  have stays (w : List A) (i : R) (mem : i∈D) : ret M e c w i∈D :=
    mem_image_of_mem _ (closed _ (reps i mem) w)
  have reflects (w : List A) (wl : w.length≤d) (i : R) : ret M e c w i∈D ↔ i∈D := by
    apply Iff.intro _ (stays w i)
    have sub : D.image (ret M e c w)⊆D := image_subset_iff.mpr (stays w)
    have equal:=eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (short w wl)])
    intro hit;obtain ⟨j,jd,eq⟩:=mem_image.mp (show ret M e c w i∈D.image (ret M e c w) by rwa [equal])
    exact (short w wl eq) ▸ jd
  have point : ∃ i : R,i∉D := by by_contra! all;exact dp' (eq_univ_of_forall all)
  have pay:=DepthPools.cost M e c Subtype.val_injective Dᶜ d (by
    intro i h w wl;exact mem_compl.mpr (fun hit => mem_compl.mp h ((reflects w wl i).mp hit))) (by
    obtain ⟨i,hi⟩:=point
    refine ⟨i,mem_compl.mpr hi,u,fun h => mem_compl.mp h ?_⟩
    change c (M.evalFrom (e i) u)∈D;rw [reset];exact mem_image_of_mem _ zin)
  have total:=DepthPools.complement c D
  have dc:=card_le_univ D
  have cap : (DepthPools.pool c D).card≤D.card := by rw [card_compl] at pay;omega
  have ins : D.image e⊆DepthPools.pool c D := by
    rintro q h;obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,stays [] i hi⟩
  have allReps : D.image e=DepthPools.pool c D := by
    apply eq_of_subset_of_card_le ins
    simpa only [card_image_of_injective _ (show Function.Injective e from Subtype.val_injective)] using cap
  have represent (q : Q) (h : q∈C) : ∃ i∈D,e i=q := by
    apply mem_image.mp
    rw [allReps];exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ h⟩
  have injective (a : A) (x y : Q) (hx : x∈C) (hy : y∈C) (eq : M.step x a=M.step y a) : x=y := by
    obtain ⟨i,_,rfl⟩:=represent _ hx;obtain ⟨j,_,rfl⟩:=represent _ hy
    exact congrArg e (short [a] (by simp;omega) (congrArg c eq))
  have word (w : List A) (x y : Q) (hx : x∈C) (hy : y∈C) (eq : M.evalFrom x w=M.evalFrom y w) : x=y := by
    induction w generalizing x y with
    | nil => exact eq
    | cons a w ih => exact injective a _ _ hx hy (ih _ _ (closed x hx [a]) (closed y hy [a]) eq)
  exact fun q h => word u q z h zin ((reset q).trans (reset z).symm)

#print axioms covers
#print axioms singleton
end SaturatedTrap
