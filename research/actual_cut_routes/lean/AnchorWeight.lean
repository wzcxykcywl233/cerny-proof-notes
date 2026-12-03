import SaturatedRows
/-! A physical entrance fibre surplus at one anchor pays the sum of all
other deficits. Every target containing it has strictly above-average mass. -/
namespace AnchorWeight
open Finset
variable {H J : Type*} [Fintype J] [Fintype H] [DecidableEq H]

def slice (f : J → H → H) (T : Finset H) (i : J) := univ.filter fun x => f i x∈T

def weight (f : J → H → H) (b : H) := ∑i : J,(univ.filter fun x => f i x=b).card

theorem target (R T : Finset H) (y : H) (m : ℕ) (w : H → ℕ)
    (sub : T⊆R) (yt : y∈T) (surplus : m+∑x∈R.erase y,(m-w x)<w y) :
    m*T.card<∑x∈T,w x:=by
  classical
  let U:=T.erase y
  have uu : U⊆R.erase y:=fun _ hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (mem_erase.mp hx).2⟩
  have debt:=sum_le_sum_of_subset_of_nonneg (f:=fun x => m-w x) uu (by intros;omega)
  have keep : ∑x∈U,m ≤ ∑x∈U,(w x+(m-w x)):=sum_le_sum (fun x _ => by omega)
  rw [sum_add_distrib] at keep
  have size : U.card+1=T.card:=card_erase_add_one yt
  have wsum:=sum_erase_add T w yt
  have same : ∑x∈U,m=U.card*m:=by simp
  rw [same] at keep
  rw [←size,Nat.mul_add,Nat.mul_one,Nat.mul_comm m U.card]
  change (∑x∈U,w x)+w y=∑x∈T,w x at wsum
  omega

theorem total (f : J → H → H) (T : Finset H) :
    ∑x∈T,weight f x=∑i : J,(slice f T i).card:=by
  classical
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_card_fiberwise_eq_card_filter univ T (f i))

theorem cell (f : J → H → H) (T : Finset H)
    (mass : Fintype.card J*T.card<∑x∈T,weight f x) :
    ∃i : J,T.card<(slice f T i).card:=by
  classical
  rw [total] at mass
  by_contra! all
  have low : (∑i : J,(slice f T i).card)≤∑_i : J,T.card:=sum_le_sum (fun i _ => all i)
  simp at low
  omega

#print axioms target
#print axioms cell
end AnchorWeight
