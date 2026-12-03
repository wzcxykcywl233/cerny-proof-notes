import StableMooreBudget
import PhysicalMooreTypes
/-! Turn a unit Moore step into an actual coarse source, discharging
the stable alternative with a cardinality test on the physical quotient. -/
namespace PhysicalFirstAxis
open Finset Module SaturatedRows MooreUnit MoorePhysical CoarseReverseBudget FirstCoarseLoss
open UniformPhaseData PhysicalOrbitPrice
open scoped Classical
variable {A I Q B : Type*} [Fintype I] [Fintype Q] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → B)

theorem fromShape (onto : Function.Surjective E) (base : Function.Injective (c ∘ e)) (v : List A)
    (decoder : ∀q,e (c q)=M.evalFrom q v) (w : List A) (first : First M e c E w)
    (axis : ∃b d : B,∃a : ℚ,tally (ret M e (E ∘ c) w)-tally ((E ∘ c) ∘ e)=a • (atom b-atom d)) :
    coarseSource M e E (w.length+v.length) :=by
  let g:=ret M e c w
  have diff : push E (CoarsePhysicalSeed.defect g)=tally (ret M e (E ∘ c) w)-tally ((E ∘ c) ∘ e):=by
    rw [CoarsePhysicalSeed.defect,map_sub,push_tally,push_tally]
    congr 1
    exact (tallied E _ base).symm
  refine ⟨w++v,g,by simp,fun i => by rw [DFA.evalFrom_of_append,←decoder];rfl,?_⟩
  by_cases mass : tally (ret M e (E ∘ c) w)=tally ((E ∘ c) ∘ e)
  · have fail : ¬(∀i k,E i=E k → ret M e (E ∘ c) w i=ret M e (E ∘ c) w k):=
      fun all => first.1 ⟨mass,all⟩
    push Not at fail
    exact Or.inr ⟨by rw [diff,mass,sub_self],fail⟩
  · obtain ⟨b,d,a,shape⟩:=axis
    have ne : b≠d:=by intro eq;rw [eq,sub_self,smul_zero,sub_eq_zero] at shape;exact mass shape
    have nz : a≠0:=by intro eq;rw [eq,zero_smul,sub_eq_zero] at shape;exact mass shape
    obtain ⟨i,bi⟩:=onto b
    obtain ⟨k,kd⟩:=onto d
    have separate : E i≠E k:=by rwa [bi,kd]
    by_cases pos : 0<a
    · refine Or.inl ⟨i,k,a,separate,pos,?_⟩;rw [diff,shape,bi,kd]
    · refine Or.inl ⟨k,i,-a,Ne.symm separate,neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) nz),?_⟩
      rw [diff,shape,bi,kd,neg_smul,←smul_neg,neg_sub]

theorem source (inj : Function.Injective e) (onto : Function.Surjective E)
    (base : Function.Bijective (c ∘ e)) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v)
    (w : List A) (first : First M e c E w)
    (room : Fintype.card Q-Fintype.card I+1-w.length+2 ≤ w.length)
    (cap : ℕ → ℕ)
    (size : ∀j,j<w.length → Nat.card (Pt M (E ∘ c) j)-Fintype.card B ≤
       cap (finrank ℚ (hidden M (E ∘ c) 0)-finrank ℚ (hidden M (E ∘ c) j)))
    (threshold : let h:=Fintype.card Q-Fintype.card I+1-w.length
      ∀p ≤ 2*h,cap p+h+1<w.length+p) :
    coarseSource M e E (w.length+v.length) :=by
  let col:=E ∘ c
  let h:=Fintype.card Q-Fintype.card I+1-w.length
  have colorOnto : Function.Surjective col:=by
    intro b;obtain ⟨i,rfl⟩:=onto b;obtain ⟨k,eq⟩:=base.2 i;exact ⟨e k,congrArg E eq⟩
  obtain ⟨j,small,one,budget⟩:=oneDrop M e col E inj onto colorOnto w rfl first.2 first.1 room
  have early : j+1<w.length:=by omega
  obtain axis | stable:=actual_or_stable M e col w.length j (fun u hu => (first.2 u hu).1) early one
  · obtain ⟨p,q,_,_,all⟩:=axis
    let u:=w.take (w.length-(j+1))
    let z:=w.drop (w.length-(j+1))
    have split : u++z=w:=List.take_append_drop ..
    have ul : u.length+j<w.length:=by simp [u];omega
    have zl : z.length ≤ j+1:=by simp [z];omega
    obtain ⟨a,row⟩:=all u ul
    have live:=row z zl;rw [split] at live
    exact fromShape M e c E onto base.1 v decoder w first ⟨_,_,a,live⟩
  · let p:=finrank ℚ (hidden M col 0)-finrank ℚ (hidden M col j)
    have upper:=StableMooreBudget.count M e col E colorOnto w rfl first.2 first.1 j (by omega) stable
    have cards:=size j (by omega)
    have lower:=threshold p budget
    change w.length+p ≤ (Nat.card (Pt M col j)-Fintype.card B)+j+1 at upper
    change Nat.card (Pt M col j)-Fintype.card B ≤ cap p at cards
    change cap p+h+1<w.length+p at lower
    change j ≤ h at small
    omega

#print axioms fromShape
#print axioms source
end PhysicalFirstAxis
