import PhysicalFirstAxis
import MooreGroupedCard

/-! Raw physical first break and finite-cardinality test imply the
coarse source required by the uniform pricing theorem. -/
namespace MooreThresholdCore
open Finset Module SaturatedRows MooreUnit MoorePhysical CoarseReverseBudget FirstCoarseLoss
open UniformPhaseData PhysicalOrbitPrice
open scoped Classical
variable {A I Q B : Type*} [Fintype Q] [Fintype I] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → B)

theorem raw (sync : M.IsSynchronizing) (inj : Function.Injective e) (onto : Function.Surjective E)
    (many : ∃p q,E p≠E q) (D : ℕ)
    (perm : ∀u : Window A D,Function.Injective (ret M e c u.val)) (inv : invariant M e c E D)
    (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v)
    (room : Fintype.card Q-Fintype.card I-D+2 ≤ D+1) (cap : ℕ → ℕ)
    (size : ∀j,(∀u : Window A j,∃p : Equiv.Perm B,∀i,ret M e (E ∘ c) u.val i=p (E (c (e i)))) →
       Nat.card (Pt M (E ∘ c) j)-Fintype.card B ≤
       cap (finrank ℚ (hidden M (E ∘ c) 0)-finrank ℚ (hidden M (E ∘ c) j)))
    (threshold : let h:=Fintype.card Q-Fintype.card I-D
      ∀p ≤ 2*h,cap p+h+1<D+1+p) :
    coarseSource M e E (Fintype.card Q-Fintype.card I+1+v.length) :=by
  obtain ⟨w,late,upper,first⟩:=bounded M e c E sync inj onto many D perm inv
  have base : Function.Bijective (c ∘ e):=Finite.injective_iff_bijective.mp (perm ⟨[],by simp⟩)
  have forEach (j : ℕ) (early : j<w.length) :=MooreBaseline.suffixes M e c E onto base j
      (fun u hu => first.2 u (by omega))
  have candidate:=PhysicalFirstAxis.source M e c E inj onto base v decoder w first (by omega) cap
    (fun j early => size j (fun u => forEach j early u.val u.property)) (by
      intro h p small
      have pBound : p≤2*(Fintype.card Q-Fintype.card I-D) := by dsimp [h] at small;omega
      have win:=threshold p pBound
      dsimp [h] at *;omega)
  obtain ⟨z,g,price,rest⟩:=candidate
  exact ⟨z,g,by omega,rest⟩

theorem finance (cap : ℕ → ℕ) (grows : ∀p,cap p+1 ≤ cap (p+1))
    (η D : ℕ) (limit : cap (2*η)+η+1<D+1+2*η) :
    ∀p≤2*η,cap p+η+1<D+1+p :=by
  have inside (p q : ℕ) (pq : p≤q) : cap p+(q-p)≤cap q:=by
    induction q with
    | zero =>
      have eq : p=0:=by omega
      subst p;simp
    | succ q ih =>
      by_cases eq : p=q+1
      · rw [eq];simp
      · have prev:=ih (by omega);have step:=grows q;omega
  intro p hp;have prior:=inside p (2*η) hp;omega

#print axioms raw
#print axioms finance
end MooreThresholdCore
