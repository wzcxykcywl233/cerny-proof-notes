import AbsorbingRoute
/-! Finite-state physical route into a closed set. The outside count
drops after each chosen entry, while particles already inside stay there. -/
namespace TerminalEntry
open Finset SaturatedRaw
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)

theorem enter (C : Finset Q) (z : Q) (zin : z∈C)
    (closed : ∀q∈C,∀u : List A,M.evalFrom q u∈C)
    (reach : ∀q,∃u : List A,M.evalFrom q u=z) (S : Finset Q) :
    ∃w : List A,w.length≤(S\C).card*(Fintype.card Q-1) ∧ ∀q∈S,M.evalFrom q w∈C :=by
  classical
  generalize hn : (S\C).card=n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases sub : S⊆C
    · exact ⟨[],by simp,fun _ mem => sub mem⟩
    obtain ⟨q,qs,qc⟩:=not_subset.mp sub
    obtain ⟨u,ul,hit⟩:=AbsorbingRoute.path M q z (reach q)
    let f:=fun x => M.evalFrom x u
    let T:=S.image f
    have contains : T\C⊆((S\C).erase q).image f:=by
      intro x hx
      obtain ⟨xt,xc⟩:=mem_sdiff.mp hx
      obtain ⟨i,ii,rfl⟩:=mem_image.mp xt
      have iq : i≠q:=by rintro rfl;change M.evalFrom i u∉C at xc;rw [hit] at xc;exact xc zin
      have ic : i∉C:=fun h => xc (closed _ h u)
      exact mem_image.mpr ⟨i,mem_erase.mpr ⟨iq,mem_sdiff.mpr ⟨ii,ic⟩⟩,rfl⟩
    have lim:=(card_le_card contains).trans card_image_le
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨qs,qc⟩),hn] at lim
    have pos : 0<n:=hn ▸ card_pos.mpr ⟨q,mem_sdiff.mpr ⟨qs,qc⟩⟩
    obtain ⟨s,sl,inside⟩:=ih (T\C).card (by omega) T rfl
    refine ⟨u++s,?_,fun i ii => (DFA.evalFrom_of_append ..) ▸ inside (f i) (mem_image_of_mem _ ii)⟩
    rw [List.length_append]
    have bound:=Nat.mul_le_mul_right (Fintype.card Q-1) (show (T\C).card+1≤n by omega)
    rw [add_mul,one_mul] at bound;omega

theorem finish (C : Finset Q) (z : Q) (zin : z∈C)
    (closed : ∀q∈C,∀u : List A,M.evalFrom q u∈C)
    (reach : ∀q,∃u : List A,M.evalFrom q u=z) (v : List A)
    (single : (C.image (fun q => M.evalFrom q v)).card≤1) :
    ∃w : List A,M.IsSynchronizingWord w ∧ w.length≤2*v.length+(img M v).card*(Fintype.card Q-1) :=by
  classical
  obtain ⟨u,ul,hit⟩:=enter M C z zin closed reach (img M v)
  have rem : ((img M v)\C).card≤(img M v).card:=card_le_card sdiff_subset
  have bound:=Nat.mul_le_mul_right (Fintype.card Q-1) rem
  refine ⟨v++u++v,⟨M.evalFrom z v,?_⟩,by simp;omega⟩
  intro q
  simp only [DFA.evalFrom_of_append]
  apply card_le_one.mp single _ (mem_image_of_mem _ (hit _ (mem_image_of_mem _ (mem_univ q)))) _
    (mem_image_of_mem _ zin)
#print axioms finish
end TerminalEntry
