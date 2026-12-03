import AnchorCut
/-! Pairing opposite translations discards the entire antisymmetric part
of the signed weights from every cut. -/
namespace AnchorSymmetric
open Finset AnchorCut
variable {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
def crossCount (B : Finset H) (j : H) := (Bᶜ.filter (fun p => p+j∈B)).card

theorem opposite (B : Finset H) (j : H) : crossCount B j=crossCount B (-j):=by
  classical
  let D:=B.image (fun x => x-j)
  have member (x : H) : x∈D ↔ x+j∈B:=by
    constructor
    · intro h;obtain ⟨q,hq,rfl⟩:=mem_image.mp h;simpa using hq
    · intro h;exact mem_image.mpr ⟨x+j,h,by simp⟩
  have first : Bᶜ.filter (fun p => p+j∈B)=D\B:=by ext p;simp only [mem_filter,mem_compl,mem_sdiff,member];tauto
  let W:=Bᶜ.filter fun p => p+(-j)∈B
  have second : W.image (fun x => x-j)=B\D:=by
    ext x
    constructor
    · intro mem;obtain ⟨q,hq,rfl⟩:=mem_image.mp mem
      obtain ⟨outside,inB⟩:=mem_filter.mp hq
      exact mem_sdiff.mpr ⟨by simpa only [sub_eq_add_neg] using inB,by rw [member,sub_add_cancel];exact mem_compl.mp outside⟩
    · intro h
      obtain ⟨xb,xd⟩:=mem_sdiff.mp h
      exact mem_image.mpr ⟨x+j,mem_filter.mpr ⟨mem_compl.mpr (fun hp => xd ((member _).mpr hp)),by simpa using xb⟩,by simp⟩
  have sd : D.card=B.card:=card_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)
  have equal:=card_sdiff_comm (s:=D) (t:=B) sd
  have wr:=congrArg card second
  rw [card_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)] at wr
  change _=W.card
  rw [crossCount,first,equal,wr]

theorem expansion (σ : H → ℤ) (B : Finset H) :
    flux σ B=∑j∈univ.erase (0:H),(crossCount B j : ℤ)*σ j:=by
  classical
  unfold flux score sectionOf
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,crossCount]

theorem negate (f : H → ℤ) :
    ∑j∈univ.erase (0:H),f (-j) = ∑j∈univ.erase (0:H),f j:=by
  classical
  let R:=univ.erase (0:H)
  have same : R.image (fun j => -j)=R:=by
    ext x
    constructor
    · intro h;obtain ⟨q,hq,rfl⟩:=mem_image.mp h;simpa [R] using hq
    · intro h;exact mem_image.mpr ⟨-x,by simpa [R] using h,neg_neg x⟩
  change (∑j∈R,f (-j))=∑j∈R,f j
  calc ∑j∈R,f (-j)=∑j∈R.image (fun k => -k),f j := (sum_image (fun _ _ _ _ e => neg_injective e)).symm
       _ = _ := by rw [same]

theorem paired (σ : H → ℤ) (B : Finset H) :
    2*flux σ B=∑j∈univ.erase (0:H),(crossCount B j : ℤ)*(σ j+σ (-j)):=by
  classical
  have flip:=negate (fun j => (crossCount B j : ℤ)*σ j)
  simp only [←opposite B] at flip
  simp_rw [mul_add]
  rw [sum_add_distrib,flip,←expansion,two_mul]

#print axioms opposite
#print axioms paired
end AnchorSymmetric
