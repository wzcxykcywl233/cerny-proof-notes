import SaturatedRows

/-! A finite family of deterministic transitions need not be reversible.
Nevertheless their common invariant signed rows live on a set where
every transition is a permutation. If every possible source can move,
each nonzero coordinate functional on that row space occurs at least twice. -/
namespace NearFixedMass
open Finset Module SaturatedRows
variable {I A : Type*} [Fintype I] [DecidableEq I]

theorem twice (S : Finset I) (g : A → I → I) (W : Submodule ℚ (Row I))
    (outside : ∀ x∈W,∀ i∉S,x i=0) (fixed : ∀ a,∀ x∈W,push (g a) x=x)
    (moved : ∀ i∈S,∃ a,g a i≠i) : 2*finrank ℚ W≤S.card := by
  classical
  let T:=univ.filter (fun i => ∃ v∈W,v i≠0)
  have member (i : I) : i∈T ↔ ∃ v∈W,v i≠0 := by simp [T]
  have sub : T⊆S := by
    intro i hi;obtain ⟨v,vw,nz⟩:=(member i).mp hi;by_contra out;exact nz (outside v vw i out)
  have support (v : Row I) (vw : v∈W) : v.support⊆T := fun i hi => (member i).mpr ⟨v,vw,Finsupp.mem_support_iff.mp hi⟩
  have onto (a : A) : T.image (g a)=T := by
    apply Eq.symm;apply eq_of_subset_of_card_le _ card_image_le
    intro i hi;obtain ⟨v,vw,nz⟩:=(member i).mp hi
    have step : v.support⊆v.support.image (g a) := by
      have inc:=Finsupp.mapDomain_support (f:=g a) (s:=v)
      change (push (g a) v).support⊆v.support.image (g a) at inc;simpa only [fixed a v vw] using inc
    obtain ⟨j,jv,hit⟩:=mem_image.mp (step (Finsupp.mem_support_iff.mpr nz))
    exact mem_image.mpr ⟨j,support v vw jv,hit⟩
  let value (i : I) : W →ₗ[ℚ] ℚ := (Finsupp.lapply i).comp W.subtype
  let D:=T.image value
  have identical (a : A) {i : I} (hi : i∈T) : value (g a i)=value i := by
    have inj:=injOn_of_card_image_eq (congrArg Finset.card (onto a))
    ext x
    change x.val (g a i)=x.val i
    have read:=Finsupp.mapDomain_apply' (T : Set I) x.val (support _ x.property) inj hi
    change (push (g a) x.val) (g a i)=x.val i at read;simpa only [fixed a _ x.property] using read
  have twiceTheSame (q : W →ₗ[ℚ] ℚ) (hq : q∈D) : 2≤(T.filter (fun i => value i=q)).card := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    obtain ⟨a,go⟩:=moved i (sub hi)
    have hit : g a i∈T := onto a ▸ mem_image_of_mem (g a) hi
    have both : {i,g a i}⊆T.filter (fun j => value j=value i) := by
      intro j hj;rcases mem_insert.mp hj with rfl|hj
      · exact mem_filter.mpr ⟨hi,rfl⟩
      · rw [mem_singleton.mp hj];exact mem_filter.mpr ⟨hit,identical a hi⟩
    simpa only [card_pair go.symm] using card_le_card both
  have total : 2*D.card≤T.card := by
    have l:=sum_le_sum twiceTheSame
    have count : ∑ q∈D,(T.filter (fun i => value i=q)).card=T.card :=
      (card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem value)).symm
    rw [count] at l;simpa [Nat.mul_comm] using l
  let eval : W →ₗ[ℚ] (↥D → ℚ) := LinearMap.pi (fun φ => φ.val)
  have faithful : Function.Injective eval := by
    intro u v eq;apply Subtype.ext;ext i
    by_cases hi : i∈T
    · exact congrFun eq (⟨value i,mem_image_of_mem value hi⟩ : ↥D)
    · have no : ∀ x∈W,x i=0 := by intro x xw;by_contra bad;exact hi ((member i).mpr ⟨x,xw,bad⟩)
      rw [no u u.property,no v v.property]
  have cnt:=LinearMap.finrank_le_finrank_of_injective faithful
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at cnt
  have room:=card_le_card sub;omega

#print axioms twice
end NearFixedMass
