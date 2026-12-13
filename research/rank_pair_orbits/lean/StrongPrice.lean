import SupportEscape
import QuotientHalf

/-! Faster prices for transitive permutations, also on the pair quotient. -/
namespace LongReturns.Window57
open Finset CommonCore ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype I] [DecidableEq I]

def PermShift (M : DFA α Q) (p : Q→I) (H : ℕ) : Prop :=
  ∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (u : List α) (g : I→I) (i : I),u.length≤H ∧
      (∀ q : Q,p (M.evalFrom q u)=g (p q)) ∧ i∈U ∧ g i∉U ∧ Function.Injective g

omit [DecidableEq I] in
private theorem raiseStrong (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : PermShift M p H) :
    StrongPush (fun m => Fibre M p (C+m*H)) := by
  intro m U un proper
  obtain ⟨u,g,i,ul,move,hi,off,uniq⟩:=shift U un proper
  refine ⟨g,i,hi,off,uniq,?_⟩
  intro x y edge a b ax by'
  obtain ⟨w,wl,eq⟩:=edge (M.evalFrom a u) (M.evalFrom b u)
    (by rw [move,ax]) (by rw [move,by'])
  exact ⟨u++w,by rw [List.length_append,Nat.add_mul,one_mul];omega,
    by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];exact eq⟩

theorem strongFibrePrice (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : PermShift M p H)
    (same : ∀ i,Fibre M p C i i)
    (start : ∃ x y,x≠y ∧ Fibre M p C x y)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+shortLayers h*H) := by
  let R (m : ℕ):=Fibre M p (C+m*H)
  have more (m n : ℕ) (le : m≤n) (i j : I) (r : R m i j) : R n i j := by
    intro x y xi yj
    obtain ⟨w,wl,eq⟩:=r _ _ xi yj
    exact ⟨w,wl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right H le) C),eq⟩
  have first : ∃ x y,x≠y ∧ R 0 x y := by simpa [R] using start
  have refl (m : ℕ) (i : I) : R m i i :=
    more 0 m (by omega) i i (by simpa [R] using same i)
  have cap:=strongEscape R refl more (raiseStrong M p C H shift) first h small
  intro e _
  by_contra! no
  let f:=p ∘ e
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact no i j ne (refl (shortLayers h) (f j) _ _ eq rfl)
  have ind : Independent (R (shortLayers h)) (univ.image f) := by
    intro x hx y hy ne cheap
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact no i j (fun eq => ne (congrArg f eq)) (cheap (e i) (e j) rfl rfl)
  have :=cap _ ind
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
  omega

theorem strongProjectedPrice (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : PermShift M p H)
    (b : List α) (e : I→Q) (ei : Function.Injective e)
    (entry : ∀ q,M.evalFrom q b=e (p q))
    (price : PairIn M (Fintype.card I) C)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+b.length+shortLayers h*H) := by
  apply strongFibrePrice M p _ H shift _ _ h small
  · intro i x y xi yi
    exact ⟨b,by omega,by rw [entry,entry,xi,yi]⟩
  let f:=Fintype.equivFin I
  obtain ⟨i,j,ne,w,wl,eq⟩:=price (e ∘ f.symm) (ei.comp f.symm.injective)
  refine ⟨f.symm i,f.symm j,fun h => ne (f.symm.injective h),?_⟩
  intro x y xi yj
  refine ⟨b++w,by rw [List.length_append];omega,?_⟩
  rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,entry,entry,xi,yj]
  exact eq

theorem strongPermutationPrice (M : DFA α Q) (b : List α) (e : I→Q) (p : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.evalFrom q b=e (p q))
    (H : ℕ)
    (perm : ∀ u : List α,u.length≤H → Function.Injective (fun i => p (M.evalFrom (e i) u)))
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ p (M.evalFrom (e i) u)∉U)
    (C : ℕ) (price : PairIn M (Fintype.card I) C)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+b.length+shortLayers h*(H+b.length)) := by
  apply strongProjectedPrice M p C (H+b.length) _ b e ei entry price h small
  intro U pos proper
  obtain ⟨i,hi,u,ul,out⟩:=exit U pos proper
  refine ⟨b++u,fun t => p (M.evalFrom (e t) u),i,by rw [List.length_append];omega,?_,
    hi,out,perm u ul⟩
  intro q
  rw [DFA.evalFrom_of_append,entry]

#print axioms strongFibrePrice
#print axioms strongProjectedPrice
#print axioms strongPermutationPrice
set_option maxHeartbeats 1200000 in
theorem strongQuotientHalf (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=Fintype.card I-1) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (price : PairIn M (Fintype.card I-1) C)
    (h : ℕ) (small : 2*h<Fintype.card I-1) :
    PairIn M (Fintype.card I-1-h) (C+v.length+2+shortLayers h*(H+1)) := by
  let p:=ret M e c v
  let J:=univ.image p
  have jc : Fintype.card J=Fintype.card I-1 := by rw [Fintype.card_coe];exact vr
  let π (i : I) : J := ⟨p i,mem_image_of_mem p (mem_univ _)⟩
  have onto : Function.Surjective π := by
    intro j
    obtain ⟨i,_,eq⟩:=mem_image.mp j.property
    exact ⟨i,Subtype.ext eq⟩
  have shift : PermShift M (π ∘ c) (H+1) := by
    intro U pos proper
    let V:=univ.filter (fun i => π i∈U)
    have vf (i : I) : i∈V ↔ π i∈U := by simp [V]
    have pos' : V.Nonempty := by
      obtain ⟨j,hj⟩:=pos
      obtain ⟨i,rfl⟩:=onto j
      exact ⟨i,(vf _).mpr hj⟩
    have proper' : V≠univ := by
      intro eq
      apply proper
      apply eq_univ_of_forall
      intro j
      obtain ⟨i,rfl⟩:=onto j
      exact (vf _).mp (by rw [eq];exact mem_univ _)
    obtain ⟨i,hi,u,ul,off⟩:=exit V pos' proper' (by rw [vf,vf,show π x=π y from Subtype.ext hit])
    let f:=ret M e c u
    have back:=pairKernel p f x y ne hit vr (pres u ul)
    obtain ⟨g,inj,eq⟩:=descendPerm π onto f
      (fun s t h => Subtype.ext (back s t (congrArg Subtype.val h)))
    refine ⟨a::u,g,π i,by simp;omega,?_,(vf _).mp hi,
      fun m => off ((vf _).mpr (by rw [eq];exact m)),inj⟩
    intro q
    rw [DFA.evalFrom_cons,entry]
    exact eq _
  let b:=a::(v++[a])
  have bl : C+b.length=C+v.length+2:=by simp [b];omega
  rw [←jc] at price small ⊢
  rw [←bl]
  apply strongProjectedPrice M (π ∘ c) C (H+1) shift b (fun i : J => e i.val)
    (fun _ _ eq => Subtype.ext (ei eq)) _ price h small
  intro q
  rw [show b=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
  exact entry _


#print axioms strongQuotientHalf
end LongReturns.Window57
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

theorem strongQuotient10 (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C)
    (h : ℕ) (small : 2*h<10) :
    PairIn M (10-h) (C+v.length+2+shortLayers h*(H+1)) := by
  exact strongQuotientHalf M a e c ei entry v x y ne hit
    (by rw [Fintype.card_fin];exact vr) H pres exit C
    (by rw [Fintype.card_fin];exact p10) h (by rw [Fintype.card_fin];exact small)

theorem strongNineToSix (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (p10 : PairIn M 10 C) :
    PairIn M 9 (C+v.length+2+2*(H+1)) ∧
    PairIn M 8 (C+v.length+2+5*(H+1)) ∧
    PairIn M 7 (C+v.length+2+8*(H+1)) ∧
    PairIn M 6 (C+v.length+2+12*(H+1)) := by
  have all:=strongQuotient10 M a e c ei entry v x y ne hit vr H pres exit C p10
  exact ⟨all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide)⟩

#print axioms strongQuotient10
#print axioms strongNineToSix
end LongReturns.Window57
