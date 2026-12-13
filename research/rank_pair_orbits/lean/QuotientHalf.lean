import FiberPrice
import ThreePair

/-! The two retained transversals imply a permutational action on the labels
of the quotient. The projection to this quotient is charged only once. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem pairKernel (p f : I→I) (x y : I) (ne : x≠y) (hit : p x=p y)
    (vr : (univ.image p).card=Fintype.card I-1)
    (pres : ∀ z∈({x,y}:Finset I),∃ z'∈({x,y}:Finset I),
      (univ.erase z).image f=univ.erase z') :
    ∀ i j,p (f i)=p (f j) → p i=p j := by
  have all (z : I) (hz : z∈({x,y}:Finset I)) : (univ.erase z).image p=univ.image p := by
    apply Subset.antisymm (image_mono p (erase_subset _ _))
    intro i hi
    obtain ⟨a,_,rfl⟩:=mem_image.mp hi
    by_cases equal : a=z
    · subst a
      rcases mem_insert.mp hz with h|h
      · rw [h]
        exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,hit.symm⟩
      rw [mem_singleton.mp h]
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,hit⟩
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨equal,mem_univ _⟩,rfl⟩
  have inj (z : I) (hz : z∈({x,y}:Finset I)) :
      Set.InjOn (p ∘ f) (↑(univ.erase z) : Set I) := by
    obtain ⟨z',zh,eq⟩:=pres z hz
    apply card_image_iff.mp
    rw [←image_image,eq,all z' zh,vr,card_erase_of_mem (mem_univ _),card_univ]
  intro i j eq
  have aux (z : I) (hz : z∈({x,y}:Finset I)) (a : i≠z) (b : j≠z) : p i=p j :=
    congrArg p (inj z hz (mem_erase.mpr ⟨a,mem_univ _⟩) (mem_erase.mpr ⟨b,mem_univ _⟩) eq)
  by_cases ix : i=x
  · by_cases jy : j=y
    · rw [ix,jy,hit]
    exact aux y (by simp) (ix.symm ▸ ne) jy
  by_cases jx : j=x
  · by_cases iy : i=y
    · rw [iy,jx,hit]
    exact aux y (by simp) iy (jx.symm ▸ ne)
  exact aux x (by simp) ix jx

omit [Fintype I] [DecidableEq I] in
theorem descendPerm {J : Type} [Fintype J] (p : I→J)
    (onto : Function.Surjective p) (f : I→I)
    (back : ∀ i j,p (f i)=p (f j) → p i=p j) :
    ∃ g : J→J,Function.Injective g ∧ ∀ i,p (f i)=g (p i) := by
  choose s hs using onto
  let g (j : J) := p (f (s j))
  have inj : Function.Injective g := by
    intro i j eq
    have := back (s i) (s j) eq
    rwa [hs,hs] at this
  refine ⟨g,inj,?_⟩
  intro i
  obtain ⟨j,hj⟩:=Finite.surjective_of_injective inj (p (f i))
  have :=back (s j) i hj
  rw [hs] at this
  exact hj.symm.trans (congrArg g this)

set_option maxHeartbeats 1200000 in
theorem quotientHalf (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (vr : (univ.image (ret M e c v)).card=Fintype.card I-1) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (C : ℕ) (price : PairIn M (Fintype.card I-1) C)
    (h : ℕ) (small : 2*h<Fintype.card I-1) :
    PairIn M (Fintype.card I-1-h) (C+v.length+2+layers h*(H+1)) := by
  let p:=ret M e c v
  let J:=univ.image p
  have jc : Fintype.card J=Fintype.card I-1 := by rw [Fintype.card_coe];exact vr
  let π (i : I) : J := ⟨p i,mem_image_of_mem p (mem_univ _)⟩
  have onto : Function.Surjective π := by
    intro j
    obtain ⟨i,_,eq⟩:=mem_image.mp j.property
    exact ⟨i,Subtype.ext eq⟩
  have shift : FibreShift M (π ∘ c) (H+1) := by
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
      fun m => off ((vf _).mpr (by rw [eq];exact m)),fun _ e => inj e⟩
    intro q
    rw [DFA.evalFrom_cons,entry]
    exact eq _
  let b:=a::(v++[a])
  have bl : C+b.length=C+v.length+2:=by simp [b];omega
  rw [←jc] at price small ⊢
  rw [←bl]
  apply projectedPrice M (π ∘ c) C (H+1) shift b (fun i : J => e i.val)
    (fun _ _ eq => Subtype.ext (ei eq)) _ price h small
  intro q
  rw [show b=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
  exact entry _

#print axioms pairKernel
#print axioms descendPerm
#print axioms quotientHalf
end LongReturns.Window57
