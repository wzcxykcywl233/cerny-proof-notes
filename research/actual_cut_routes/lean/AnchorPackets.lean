import SaturatedRows
/-! Convex surplus for batches of actual rows, each of which is the
same mass-(r+1) packet with one marked atom removed. -/
namespace AnchorPackets
open Finset
open scoped Classical
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
def capacity (n : I → ℕ) (T : Finset I) := ∑x∈T,n x
def support (n : I → ℕ) := univ.filter fun x => 0<n x
def drift (n : K → I → ℕ) (mix : K → ℚ) (x : I) := (∑k : K,mix k*(n k x : ℚ))-1
def value (σ : I → ℚ) (T : Finset I) := ∑x∈T,σ x
def pull (f : I → I) (T : Finset I) := univ.filter fun x => f x∈T

theorem average (n : K → I → ℕ) (mix : K → ℚ) (T : Finset I) :
    value (drift n mix) T=(∑k : K,mix k*(capacity (n k) T : ℚ))-T.card:=by
  unfold value drift capacity
  rw [sum_sub_distrib,sum_comm]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_sum,mul_sum]

theorem whole (n : K → I → ℕ) (mix : K → ℚ) (one : ∑k : K,mix k=1)
    (mass : ∀k,capacity (n k) univ=Fintype.card I+1) :
    value (drift n mix) univ=1:=by
  rw [average]
  simp_rw [mass]
  rw [←sum_mul,one,one_mul,card_univ,Nat.cast_add,Nat.cast_one];ring

theorem batch (n : K → I → ℕ) (mix : K → ℚ) (nonnegative : ∀k,0≤ mix k) (one : ∑k : K,mix k=1)
    (T : Finset I) (pos : 0<value (drift n mix) T) : ∃k,T.card<capacity (n k) T:=by
  rw [average] at pos
  by_contra! all
  have lim : (∑k : K,mix k*(capacity (n k) T : ℚ))≤∑k : K,mix k*T.card:=
    sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast all k) (nonnegative k))
  rw [←sum_mul,one,one_mul] at lim;linarith

def marked (f : I → I) (p : I) (n : I → ℕ) :=
    ∀x,(univ.filter (fun j => f j=x)).card + (if p=x then 1 else 0) = n x

theorem markIn {f : I → I} {p : I} {n : I → ℕ} (h : marked f p n) : p∈support n:=by
  have eq:=h p;simp at eq
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem outputIn {f : I → I} {p : I} {n : I → ℕ} (h : marked f p n) (j : I) : f j∈support n:=by
  have cnt : 0<(univ.filter (fun x => f x=f j)).card:=card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq:=h (f j)
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem actual {f : I → I} {p : I} {n : I → ℕ} (h : marked f p n) (T : Finset I) :
    (pull f T).card+(if p∈T then 1 else 0)=capacity n T:=by
  classical
  have eq:=sum_congr (rfl : T=T) (fun x _ => h x)
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter] at eq
  simpa [capacity,pull] using eq

theorem part {n : I → ℕ} (T : Finset I) (more : T.card<capacity n T) : (T∩support n).Nonempty:=by
  classical
  by_contra! empty
  have zero : capacity n T=0:=by
    apply sum_eq_zero;intro i hi
    by_contra! non
    have root : i∈support n:=mem_filter.mpr ⟨mem_univ _,by omega⟩
    have inside : i∈T∩support n:=mem_inter.mpr ⟨hi,root⟩
    rw [empty] at inside;exact notMem_empty _ inside
  omega

#print axioms whole
#print axioms batch
#print axioms actual
end AnchorPackets
