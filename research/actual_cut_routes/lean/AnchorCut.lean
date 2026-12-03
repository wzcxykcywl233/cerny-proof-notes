import AnchorWeight
import AnchorBoundary
/-! A signed positive cut selects a translated punctured cell with
positive next score while preserving the entire desired cell slice. -/
namespace AnchorCut
open Finset
variable {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]

def sectionOf (B : Finset H) (p : H) := (univ.erase (0:H)).filter fun j => p+j∈B
def score (σ : H → ℤ) (S : Finset H) := ∑j∈S,σ j
def flux (σ : H → ℤ) (B : Finset H) := ∑p∈Bᶜ,score σ (sectionOf B p)

theorem preserves (B : Finset H) (p : H) (away : p∉B) :
    B.card≤(sectionOf B p).card:=by
  let s:=B.image (fun x => x-p)
  have sub : s⊆sectionOf B p:=by
    intro j h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    have nz : x-p≠0:=fun e => away (sub_eq_zero.mp e ▸ hx)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,by rwa [add_comm,sub_add_cancel]⟩
  have lim:=card_le_card sub
  dsimp only [s] at lim
  rwa [card_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)] at lim

theorem choose (σ : H → ℤ) (full : 0<score σ (univ.erase 0))
    (cut : ∀B : Finset H,B.Nonempty → B≠univ → 0<flux σ B)
    (B : Finset H) (k : ℕ) (more : k<B.card) (room : k<(univ.erase (0:H)).card) :
    ∃p : H,0<score σ (sectionOf B p) ∧ k<(sectionOf B p).card:=by
  classical
  by_cases whole : B=univ
  · subst B;exact ⟨0,by simpa [sectionOf] using full,by simpa [sectionOf] using room⟩
  have pos:=cut B (card_pos.mp (by omega)) whole
  have some : ∃p∈Bᶜ,0<score σ (sectionOf B p):=by
    by_contra! all
    have lim := Finset.sum_nonpos all
    exact (not_lt_of_ge lim) pos
  obtain ⟨p,hp,ok⟩:=some
  exact ⟨p,ok,more.trans_le (preserves B p (mem_compl.mp hp))⟩

theorem realMass (w : H → ℕ) (m : ℕ) (S : Finset H) :
    0<score (fun x => (w x : ℤ)-m) S ↔ m*S.card<∑x∈S,w x:=by
  change 0<(∑x∈S,((w x : ℤ)-m)) ↔ _
  rw [sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,←Nat.cast_sum,←Nat.cast_mul]
  rw [sub_pos,Nat.cast_lt,Nat.mul_comm]
#print axioms choose
#print axioms realMass
end AnchorCut
