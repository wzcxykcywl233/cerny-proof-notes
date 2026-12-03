import SignedProbeMask
import MooreBaseline
import ChooseProbes
/-! Group scalar probes by the suffix that produces a full unit-root
observation. Nonzero fibres have a unique source colour and are binary. -/
namespace GroupedProbeCount
open scoped Classical
open Finset Module SaturatedRows
variable {V W B : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Fintype B]

def separates (f : W → V →ₗ[ℚ] Row B) := ∀x y,(∀w,f w x=f w y) → x=y
def rooted (f : W → V →ₗ[ℚ] Row B) (perm : W → Equiv.Perm B) (x : V) :=
  ∃(b : B) (out : W → B),∀w,f w x=atom (out w)-atom (perm w b)

theorem rangeRoots (f : V →ₗ[ℚ] Row B) (S : Finset V)
    (each : ∀x∈S,∃b d,f x=atom b-atom d) :
    ((S.image f).erase 0).card ≤ 2*(2^(finrank ℚ f.range)-1) := by
  let c (b : B): f.range →ₗ[ℚ] ℚ :=(Finsupp.lapply b).comp f.range.subtype
  have sep : ∀x y : f.range,(∀b,c b x=c b y) → x=y:=fun x y h => Subtype.ext (Finsupp.ext h)
  obtain ⟨t,small,probe⟩:=ChooseProbes.choose c sep
  let U:=(S.image f).erase 0
  have source (a : Row B) (ha : a∈U) : ∃x∈S,f x=a:=mem_image.mp (mem_erase.mp ha).2
  have member (a : Row B) (ha : a∈U) : a∈f.range:=by obtain ⟨x,_,rfl⟩:=source a ha;exact ⟨x,rfl⟩
  have bound:=SignedProbeMask.count t U (fun a b => a b)
    (by intro a ha;obtain ⟨x,hx,rfl⟩:=source a ha;obtain ⟨i,k,eq⟩:=each x hx;exact ⟨i,k,fun b => congrArg (fun u : Row B => u b) eq⟩)
    (by
      intro a ha;by_contra! zero
      have h : (⟨a,member a ha⟩ : f.range)=0:=probe _ _ (fun b hb => by simpa [c] using zero b hb)
      exact (mem_erase.mp ha).1 (congrArg Subtype.val h))
    (by
      intro a ha b hb eq
      exact congrArg Subtype.val (probe (⟨a,member a ha⟩ : f.range) ⟨b,member b hb⟩ eq))
  exact bound.trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) small) 1))

theorem slice (f : W → V →ₗ[ℚ] Row B) (sep : separates f) (perm : W → Equiv.Perm B)
    (S : Finset V) (each : ∀x∈S,rooted f perm x) (w : W) (y : Row B) (nonzero : y≠0) :
    (S.filter fun x => f w x=y).card ≤ 2^finrank ℚ (f w).ker :=by
  let T:=S.filter fun x => f w x=y
  by_cases empty : T=∅
  · change T.card≤_;simp [empty]
  obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  have sA:=mem_filter.mp ha
  obtain ⟨b₀,o₀,h₀⟩:=each a sA.1
  let g (x : T) : (f w).ker:=⟨x.val-a,by rw [LinearMap.mem_ker,map_sub,(mem_filter.mp x.property).2,sA.2,sub_self]⟩
  have inject : Function.Injective g:=by
    intro x z eq;exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val eq))
  let test (i : W×B) : (f w).ker →ₗ[ℚ] ℚ:=(Finsupp.lapply i.2).comp ((f i.1).comp (f w).ker.subtype)
  have uni : ∀x z : (f w).ker,(∀i,test i x=test i z) → x=z:=by
    intro x z eq;exact Subtype.ext (sep _ _ (fun u => Finsupp.ext (fun k => eq (u,k))))
  let prior (i : W×B):ℚ:=(atom (o₀ i.1)) i.2
  have cube:=ChooseProbes.binary test uni (univ.image g) (fun i => -prior i) (fun i => 1-prior i) (by
    intro d hd i
    obtain ⟨x,_,rfl⟩:=mem_image.mp hd
    obtain ⟨b,o,h⟩:=each x.val (mem_filter.mp x.property).1
    have eq : f w x.val=f w a:=(mem_filter.mp x.property).2.trans sA.2.symm
    have nz : f w x.val≠0:=eq ▸ (sA.2 ▸ nonzero)
    rw [h,h₀] at eq;rw [h] at nz
    have same:=MooreBaseline.signedSource perm o o₀ b b₀ w nz eq
    change (f i.1 (x.val-a)) i.2= -prior i ∨ (f i.1 (x.val-a)) i.2=1-prior i
    rw [map_sub,h,h₀,same,sub_sub_sub_cancel_right]
    change (atom (o i.1)) i.2-(atom (o₀ i.1)) i.2 = -_ ∨ _=_
    dsimp only [prior]
    by_cases hit : o i.1=i.2
    · right;simp [atom,Finsupp.single_apply,hit]
    · left;simp [atom,Finsupp.single_apply,hit])
  simpa only [card_image_of_injective _ inject,card_univ,Fintype.card_coe] using cube

#print axioms rangeRoots
#print axioms slice
end GroupedProbeCount
