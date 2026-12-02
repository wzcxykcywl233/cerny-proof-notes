import CliqueCert
import WeightedHoleEscape
import EdgeOrbitSix

/-! Every four-point set meets a moderately cheap kernel pair. Every point
belongs to one such pair. Together these suffice to color the physical table
with three colors so that colliding colors route to a true kernel edge. -/
namespace ColorBall
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth

theorem cover (adj : I → I → Prop) (sym : ∀ x y,adj x y → adj y x)
    (irr : ∀ x,¬adj x x) (star : ∀ x,∃ y,adj x y)
    (four : ∀ T : Edge,T.card=4 → ∃ x∈T,∃ y∈T,adj x y) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ adj x y := by
  let pt (i : CliqueCert.E) := adj (CliqueCert.left i) (CliqueCert.right i)
  have transfer (x y : I) (ne : x≠y) : pt (CliqueCert.edgeKey x y) ↔ adj x y := by
    unfold pt
    obtain ⟨l,r⟩|⟨l,r⟩ := CliqueCert.endpts x y ne
    · rw [l,r]
    · rw [l,r];exact ⟨sym _ _,sym _ _⟩
  have each (j : Fin 21) : ∃ i∈CliqueCert.groups j,pt i := by
    by_cases small : j.val<15
    · let k : Fin 15 := ⟨j.val,small⟩
      obtain ⟨x,hx,y,hy,ok⟩ := four (CliqueCert.testFour k) (CliqueCert.fourSize k)
      have ne : x≠y := fun eq => irr y (eq ▸ ok)
      exact ⟨_,CliqueCert.containsFour k x y ne hx hy,(transfer x y ne).mpr ok⟩
    · let x : I := ⟨j.val-15,by omega⟩
      obtain ⟨y,ok⟩ := star x
      have ne : x≠y := fun eq => irr y (eq ▸ ok)
      have index : (⟨15+x.val,by dsimp [x];omega⟩:Fin 21)=j := Fin.ext (by dsimp [x];omega)
      exact ⟨_,index ▸ CliqueCert.containsStar x y ne,(transfer x y ne).mpr ok⟩
  obtain ⟨j,all⟩ := CliqueCert.select pt each
  refine ⟨_,CliqueCert.properColor j,?_⟩
  intro x y eq
  by_cases ne : x=y
  · exact Or.inl ne
  · exact Or.inr ((transfer x y ne).mp (all _ (CliqueCert.pairInClass j x y ne eq)))

def CheapPair (A : Set Perm) (p : A → ℕ) (B : ℕ) (K : Edge) (x y : I) : Prop :=
  x≠y ∧ ∃ w : List A,cost p w≤B ∧ pre A K w={x,y}

theorem kernel (A : Set Perm) (p : A → ℕ) (b t v : ℕ)
    (two : Growth (action A) p b 2) (three : Growth (action A) p t 3)
    (four : Growth (action A) p v 4) (room : v≤t+b) (K : Edge) (kk : K.card=2) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p (t+b) K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := WeightedHoleEscape.moves p b t two three Tᶜ K cc kk
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩

#print axioms kernel
end ColorBall
