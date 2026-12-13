import ThreePair

/-! On the ten labels of a collapsed pair, a nine-set misses one point.
Two short returns suffice to move a hole away from any prescribed pair. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

private theorem kernel (p f : I→I) (x y : I) (ne : x≠y) (hit : p x=p y)
    (vr : (univ.image p).card=10)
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
    rw [←image_image,eq,all z' zh,vr,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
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

set_option maxHeartbeats 1400000 in
theorem moveHole (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (p : I→I)
    (x y : I) (ne : x≠y) (hit : p x=p y)
    (vr : (univ.image p).card=10) (H : ℕ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z')
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (r : Fin 9→Q) (K : Finset I) (kc : K.card=2) :
    ∃ w : List α,w.length≤2*(H+1) ∧ ∃ j∈univ.image p,j∉K ∧
      ∀ i : Fin 9,p (c (M.evalFrom (r i) w))≠j := by
  classical
  let holes (m : ℕ):=(univ.image p).filter (fun j =>
    ∃ w : List α,w.length≤ m ∧ ∀ i : Fin 9,p (c (M.evalFrom (r i) w))≠j)
  have initial : 0<(holes 0).card := by
    let Y:=univ.image (fun i => p (c (r i)))
    have card : Y.card≤9:=card_image_le.trans (by simp)
    have sub : ¬univ.image p⊆Y:=fun h => by have := card_le_card h;omega
    obtain ⟨z,mem,out⟩:=not_subset.mp sub
    apply card_pos.mpr
    refine ⟨z,mem_filter.mpr ⟨mem,[],by simp,?_⟩⟩
    intro i eq
    apply out
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  have grow (m : ℕ) (low : 0<(holes m).card) (small : (holes m).card≤2) :
      (holes m).card<(holes (m+(H+1))).card := by
    let U:=univ.filter (fun i => p i∈holes m)
    have uf (i : I) : i∈U ↔ p i∈holes m := by simp [U]
    have pos : U.Nonempty := by
      obtain ⟨z,hz⟩:=card_pos.mp low
      obtain ⟨i,_,eq⟩:=mem_image.mp (mem_filter.mp hz).1
      exact ⟨i,(uf _).mpr (eq.symm ▸ hz)⟩
    have proper : U≠univ := by
      intro full
      have sub : univ.image p⊆holes m := by
        intro j hj
        obtain ⟨i,_,rfl⟩:=mem_image.mp hj
        exact (uf _).mp (full ▸ mem_univ _)
      have := card_le_card sub
      omega
    obtain ⟨i,hu,u,ul,out⟩:=exit U pos proper (by rw [uf,uf,hit])
    obtain ⟨_,w,wl,absent⟩:=mem_filter.mp ((uf _).mp hu)
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨mem,v,vl,off⟩:=mem_filter.mp hz
      exact mem_filter.mpr ⟨mem,v,by omega,off⟩
    intro back
    apply out
    apply (uf _).mpr
    apply back
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),w++(a::u),by simp;omega,?_⟩
    intro j eq
    rw [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] at eq
    exact absent j (kernel p (ret M e c u) x y ne hit vr (pres u ul) _ i eq)
  by_contra! no
  have small (m : ℕ) (bound : m≤2*(H+1)) : (holes m).card≤2 := by
    rw [←kc]
    apply card_le_card
    intro j hj
    obtain ⟨ok,w,wl,miss⟩:=mem_filter.mp hj
    by_contra outside
    obtain ⟨i,eq⟩:=no w (wl.trans bound) j ok outside
    exact miss i eq
  have a1:=grow 0 initial (small 0 (by omega))
  rw [zero_add] at a1
  have a2:=grow (H+1) (by omega) (small _ (by omega))
  have := small ((H+1)+(H+1)) (by omega)
  omega

#print axioms moveHole
end LongReturns.Window57
