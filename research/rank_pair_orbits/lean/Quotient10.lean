import QuotientHalf

/-! Prices from ten labels down to six using the same short returns. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

theorem quotient10 (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C)
    (h : ℕ) (small : 2*h<10) :
    PairIn M (10-h) (C+v.length+2+layers h*(H+1)) := by
  exact quotientHalf M a e c ei entry v x y ne hit
    (by rw [Fintype.card_fin];exact vr) H pres exit C
    (by rw [Fintype.card_fin];exact p10) h (by rw [Fintype.card_fin];exact small)

theorem nineToSix (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C) :
    PairIn M 9 (C+v.length+2+2*(H+1)) ∧
    PairIn M 8 (C+v.length+2+5*(H+1)) ∧
    PairIn M 7 (C+v.length+2+9*(H+1)) ∧
    PairIn M 6 (C+v.length+2+14*(H+1)) := by
  have all:=quotient10 M a e c ei entry v x y ne hit vr H pres exit C p10
  exact ⟨all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide)⟩

#print axioms quotient10
#print axioms nineToSix
end LongReturns.Window57
