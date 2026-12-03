import MooreRawAll
/-! Absolute final constants and the single-letter entrance case. -/
namespace MooreQuadratic
open Finset SaturatedRaw MooreRawAll
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

theorem price (N r t : ℕ) (pos : 0<r) (size : r≤N) :
    2*t+budget (N-r) r t≤8*N*r+10*t*r^2:=by
  obtain ⟨e,eq⟩:=Nat.exists_eq_add_of_le size
  subst N
  rw [Nat.add_sub_cancel_left]
  have r1 : 1≤r:=pos
  have rr : r≤r^2:=by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left r r1
  have rt:=Nat.mul_le_mul_left t rr
  have t1 : t≤t*r:=by simpa using Nat.mul_le_mul_left t r1
  unfold budget
  nlinarith only [rr,rt,t1]

theorem word (M : DFA A Q) (sync : M.IsSynchronizing) (v : List A) (D : ℕ)
    (short : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card)
    (room : Fintype.card Q-(img M v).card-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-(img M v).card-D; 2^(2*η+1)-η-1<D+1) :
    ∃z : List A,M.IsSynchronizingWord z ∧
      z.length≤8*Fintype.card Q*(img M v).card+10*v.length*(img M v).card^2:=by
  obtain ⟨z,done,cost⟩:=MooreRawAll.table M v D sync short room large
  have pos : 0<(img M v).card:=card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  exact ⟨z,done,cost.trans (price _ _ _ pos (card_le_univ _))⟩

theorem letter (M : DFA A Q) (sync : M.IsSynchronizing) (a : A) (D : ℕ)
    (short : ∀u : List A,u.length≤D → (img M ([a]++u++[a])).card=(img M [a]).card)
    (room : Fintype.card Q-(img M [a]).card-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-(img M [a]).card-D; 2^(2*η+1)-η-1<D+1) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤18*Fintype.card Q*(img M [a]).card:=by
  obtain ⟨z,done,cost⟩:=word M sync [a] D short room large
  simp only [List.length_singleton,mul_one,pow_two] at cost
  have lim:=Nat.mul_le_mul_right (img M [a]).card (card_le_univ (img M [a]))
  exact ⟨z,done,by nlinarith only [cost,lim]⟩

#print axioms word
#print axioms letter
end MooreQuadratic
