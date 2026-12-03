import SaturatedRows

/-! A cyclic translate can keep the anchor while retaining every target
point in a proper cell.  If the whole cell is selected, filling all
but one point suffices. -/
namespace AnchorBoundary
open Finset
variable {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]

theorem crossing (g : H) (gen : ∀a b : H,∃n : ℕ,a+n • g=b)
    (B : Finset H) (nonempty : B.Nonempty) (proper : B≠univ) :
    ∃p : H,p∉B ∧ p+g∈B:=by
  classical
  obtain ⟨a,_,ha⟩:=not_subset.mp (show ¬univ⊆B from fun h => proper (eq_univ_of_forall fun x => h (mem_univ x)))
  obtain ⟨b,hb⟩:=nonempty
  obtain ⟨n,hit⟩:=gen a b
  by_contra! none
  have out (l : ℕ) : a+l • g∉B:=by
    induction l with
    | zero => simpa using ha
    | succ l ih => simpa only [succ_nsmul,←add_assoc] using none _ ih
  exact out n (hit ▸ hb)

theorem choose (c y : H) (yc : y≠c) (gen : ∀a b : H,∃n : ℕ,a+n • (y-c)=b)
    (B : Finset H) (k : ℕ) (more : k<B.card) (room : k<(univ.erase c).card) :
    ∃s : H,y+s∈B ∧ k<((univ.erase c).filter fun x => x+s∈B).card:=by
  classical
  by_cases all : B=univ
  · exact ⟨0,all ▸ mem_univ _,by simpa [all] using room⟩
  obtain ⟨p,hole,anchor⟩:=crossing (y-c) gen B (card_pos.mp (by omega)) all
  let s:=p-c
  have into : B.image (fun b => b-s)⊆(univ.erase c).filter fun x => x+s∈B:=by
    intro x h;obtain ⟨b,hb,rfl⟩:=mem_image.mp h
    have diff : b-s≠c:=by
      intro eq
      have bp : b=p:=calc
        b = c+s := sub_eq_iff_eq_add.mp eq
        _ = p := by dsimp [s];abel
      exact hole (bp ▸ hb)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨diff,mem_univ _⟩,by simpa using hb⟩
  have lim:=card_le_card into
  rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at lim
  exact ⟨s,(show y+s=p+(y-c) by dsimp [s];abel) ▸ anchor,more.trans_le lim⟩
#print axioms crossing
#print axioms choose
end AnchorBoundary
