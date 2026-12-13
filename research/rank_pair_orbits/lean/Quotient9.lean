import MoveHole

/-! Rank-nine pricing through the projected ten-label action.
Short returns use the original alphabet. The singular tail reads ava once. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

set_option maxHeartbeats 1200000 in
theorem quotient9 (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C) :
    PairIn M 9 (C+v.length+2+2*(H+1)) := by
  let p:=ret M e c v
  let J:=univ.image p
  have jc : J.card=10:=vr
  let f : Fin 10 ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,jc])).symm
  obtain ⟨s,t,st,z,zl,eq⟩:=p10 (fun i => e (f i).val)
    (fun _ _ he => f.injective (Subtype.ext (ei he)))
  let K:Finset I:={(f s).val,(f t).val}
  have kc : K.card=2:=card_pair (fun h => st (f.injective (Subtype.ext h)))
  intro r _
  obtain ⟨w,wl,j,hj,absent,miss⟩:=moveHole M a e c entry p x y ne hit vr H pres exit r K kc
  let b:=w++(a::(v++[a]))
  have bl : b.length≤v.length+2+2*(H+1):=by simp [b];omega
  let g (i : Fin 9):=p (c (M.evalFrom (r i) w))
  have gate (i : Fin 9) : M.evalFrom (r i) b=e (g i) := by
    rw [show b=w++(a::(v++[a])) from rfl,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,
      DFA.evalFrom_of_append]
    exact entry _
  by_cases inj : Function.Injective g
  swap
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,h,eff,neq⟩:=inj
    exact ⟨i,h,neq,b,by omega,by rw [gate,gate,eff]⟩
  have all : univ.image g=J.erase j := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩:=mem_image.mp ha
      exact mem_erase.mpr ⟨miss i,mem_image_of_mem p (mem_univ _)⟩
    rw [card_erase_of_mem (show j∈J from hj),jc,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have cover (u : Fin 10) (hu : (f u).val∈K) : ∃ i,g i=(f u).val := by
    have member : (f u).val∈J.erase j:=mem_erase.mpr ⟨fun e => absent (e ▸ hu),(f u).property⟩
    rw [←all] at member
    obtain ⟨i,_,h⟩:=mem_image.mp member
    exact ⟨i,h⟩
  obtain ⟨i,hi⟩:=cover s (by simp [K])
  obtain ⟨h,hh⟩:=cover t (by simp [K])
  have ih : i≠h:=fun e => st (f.injective (Subtype.ext
    (hi.symm.trans ((congrArg g e).trans hh))))
  refine ⟨i,h,ih,b++z,by rw [List.length_append];omega,?_⟩
  rw [DFA.evalFrom_of_append _ _ b z,DFA.evalFrom_of_append _ _ b z,gate,gate,hi,hh]
  exact eq

#print axioms quotient9
end LongReturns.Window57
