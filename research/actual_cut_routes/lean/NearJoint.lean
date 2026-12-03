import SaturatedTests

/-! All raw letters together consume the same loss of dimension at the
last still-bijective depth. This gives a physical common signature-rank
bound, independent of the alphabet size. -/
namespace NearJoint
open Finset Module SaturatedRows SaturatedLayers
variable {Q I A : Type*} [Fintype Q] [Fintype I]

noncomputable def signature (M : DFA A Q) (c : Q → I) : Row Q →ₗ[ℚ] (A → Row I) :=
  LinearMap.pi (fun a => test M c a)
noncomputable def restricted (M : DFA A Q) (c : Q → I) := (signature M c).comp (push c).ker.subtype

theorem bound (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (d : ℕ) (dp : 0<d)
    (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w)) :
    finrank ℚ (restricted M c).range+(d-1)≤Fintype.card Q-Fintype.card I := by
  obtain ⟨inside,grows⟩:=SaturatedLayers.strict M e c d short late
  let H:=level M e (d-1)
  let K:=(push c).ker
  have hk : H≤K := (mono M e (Nat.sub_le _ _)).trans inside
  let inclusion:=Submodule.inclusion hk
  have inj : Function.Injective inclusion := Submodule.inclusion_injective hk
  have killed : inclusion.range≤(restricted M c).ker := by
    rintro _ ⟨x,rfl⟩
    change (signature M c x.val)=0
    funext a;exact previous M e c d dp short a x.property
  have low:=Submodule.finrank_mono killed
  rw [LinearMap.finrank_range_of_inj inj] at low
  have floor (i : ℕ) (il : i≤d) : i≤finrank ℚ (level M e i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have a:=ih (by omega);have b:=Submodule.finrank_lt_finrank_of_lt (grows i (by omega));omega
  have room:=(restricted M c).finrank_range_add_finrank_ker
  have initial:=floor (d-1) (Nat.sub_le _ _)
  change finrank ℚ (level M e (d-1))≤finrank ℚ (restricted M c).ker at low
  rw [ker_size c onto] at room
  omega

theorem comp {X Y Z : Type*} (g : X → Y) (f : Y → Z) (x : Row X) :
    push f (push g x)=push (f ∘ g) x := Finsupp.mapDomain_comp.symm

#print axioms bound
end NearJoint
