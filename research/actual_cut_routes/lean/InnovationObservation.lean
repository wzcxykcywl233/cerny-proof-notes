import InnovationMasks

/-! Reachable and observable linear spaces for one genuine target. Their
quotient dimension can be calculated on the concrete return transitions. -/
namespace InnovationObservation
open Module InnovationOrbit
variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

def wordOp (T : A → Module.End K V) : List A → Module.End K V
  | [] => 1
  | a::u => T a*wordOp T u

theorem eval (T : A → Module.End K V) (u : List A) (h : V) : wordOp T u h=orbit T h u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (T a) ih

theorem append (T : A → Module.End K V) (u v : List A) : wordOp T (u++v)=wordOp T u*wordOp T v := by
  induction u with
  | nil => simp [wordOp]
  | cons a u ih => simp [wordOp,ih,mul_assoc]

def cyclic (T : A → Module.End K V) (h : V) := Submodule.span K (Set.range (fun w : List A => orbit T h w))

theorem init (T : A → Module.End K V) (h : V) : h∈cyclic T h := Submodule.subset_span ⟨[],rfl⟩

theorem closed (T : A → Module.End K V) (h : V) (a : A) : Stable (cyclic T h) (T a) := by
  change cyclic T h ≤ (cyclic T h).comap (T a)
  apply Submodule.span_le.mpr
  rintro x ⟨w,rfl⟩
  exact Submodule.subset_span ⟨a::w,rfl⟩

def unseen (T : A → Module.End K V) (Z : Submodule K V) := ⨅ w : List A,Z.comap (wordOp T w)

theorem unseen_iff (T : A → Module.End K V) (Z : Submodule K V) (x : V) :
    x∈unseen T Z ↔ ∀ w : List A,wordOp T w x∈Z := by simp [unseen,Submodule.mem_iInf]

theorem unseen_closed (T : A → Module.End K V) (Z : Submodule K V) (a : A) : Stable (unseen T Z) (T a) := by
  intro x hx
  apply (unseen_iff T Z _).mpr;intro u
  have hit := (unseen_iff T Z x).mp hx (u++[a])
  rw [append] at hit
  simpa [wordOp] using hit

theorem unseen_le (T : A → Module.End K V) (Z : Submodule K V) : unseen T Z ≤ Z :=
  fun x hx => (unseen_iff T Z x).mp hx []

def null (T : A → Module.End K V) (h : V) (Z : Submodule K V) := cyclic T h ⊓ unseen T Z

theorem null_closed (T : A → Module.End K V) (h : V) (Z : Submodule K V) (a : A) : Stable (null T h Z) (T a) :=
  fun x hx => ⟨closed T h a _ hx.1,unseen_closed T Z a _ hx.2⟩

end InnovationObservation
