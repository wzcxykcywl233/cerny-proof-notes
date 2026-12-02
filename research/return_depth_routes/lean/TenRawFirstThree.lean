import TenKernelChart
import TenChartTransfer

/-! First singular return at the third intermediate letter on any ten-state
carrier and any rank-five original letter. All coordinates are constructed. -/
namespace TenRawFirstThree
open TenMoves TenCoordinates TenKernelChart Finset

theorem small_image {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (f : α) (r : I → Q) (g : Q → I) (entry : ∀ q, M.step q f=r (g q))
    (s : List α) (bad : ¬ Function.Injective (fun i => g (M.evalFrom (r i) s))) :
    (univ.image (fun q => M.evalFrom q (f::(s++[f])))).card≤4 := by
  let b (i : I) := g (M.evalFrom (r i) s)
  have small : (univ.image b).card≤4 := by
    have bound := (univ.image b).card_le_univ
    by_contra! big
    have eq : (univ.image b).card=(univ : Finset I).card := by simp at bound ⊢;omega
    exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
  have sub : univ.image (fun q => M.evalFrom q (f::(s++[f]))) ⊆ (univ.image b).image r := by
    intro q h; obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨g p,mem_univ _,rfl⟩,by simp [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,b]⟩
  exact (card_le_card sub).trans (card_image_le.trans small)

theorem raw {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (n : Fintype.card Q=10) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (f : α) (r : I → Q) (g : Q → I) (entry : ∀ q, M.step q f=r (g q))
    (short : ∀ (s : List α), s.length≤2 → Function.Injective (fun i => g (M.evalFrom (r i) s)))
    (v : List α) (vl : v.length≤2) (z : α)
    (bad : ¬ Function.Injective (fun i => g (M.evalFrom (r i) (v++[z])))) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  have ir : Function.Injective (fun i => g (r i)) := short [] (by simp)
  have inj : Function.Injective r := fun i j h => ir (congrArg g h)
  let ρ := Equiv.ofBijective (fun i => g (r i)) (Finite.injective_iff_bijective.mp ir)
  let k (q : Q) := ρ.symm (g q)
  have kr (i : I) : k (r i)=i := ρ.symm_apply_apply i
  obtain ⟨U,rep⟩ := physical n r inj
  let t (i : I) := k (U (slot i))
  have coord (q : Point) : k (U q)=extend t q := by
    rcases split_point q with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp [rep,kr]
    · simp [t]
  rcases shape_or_large t with large|⟨L,R,c,shape,acts⟩
  · have cards (i : I) : (CernyFiberLift.fiber k i).card=(CernyFiberLift.fiber (extend t) i).card := by
      have eq : (CernyFiberLift.fiber (extend t) i).image U=CernyFiberLift.fiber k i := by
        ext q
        constructor
        · intro h; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
          apply mem_filter.mpr;exact ⟨mem_univ _,(coord s).trans (mem_filter.mp hs).2⟩
        · intro h
          exact mem_image.mpr ⟨U.symm q,mem_filter.mpr ⟨mem_univ _,by
                rw [←coord,Equiv.apply_symm_apply];exact (mem_filter.mp h).2⟩,U.apply_symm_apply _⟩
      rw [←eq,card_image_of_injective _ U.injective]
    let u := f::((v++[z])++[f])
    have ul : u.length≤5 := by simp [u];omega
    apply CernyFiberLift.ten_from_fiber_sum M hs n u ul (small_image M f r g entry (v++[z]) bad)
      f k (fun i => r (ρ i)) (fun q => by simp [k,entry]) ∅ (by simp) 0 (by simp)
    simpa [cards,weight] using large
  · let T := relabel L R
    let V := T.symm.trans U
    have lift (i) : V (reps i)=r (L.symm i) := by
      have eq : T.symm (reps i)=reps (L.symm i) := T.symm_apply_eq.mpr (by simp [T])
      change U (T.symm (reps i))=_
      rw [eq,rep]
    have labels (q) : extend c q=L (ρ.symm (g (V q))) := by
      have h := relabel_blocks t c L R acts (T.symm q)
      rw [show relabel L R (T.symm q)=q from T.apply_symm_apply q] at h
      exact h.trans (congrArg L (coord (T.symm q)).symm)
    exact TenChartTransfer.reindex M hs reach f r g entry c shape V L ρ lift labels short v vl z bad

#print axioms raw
end TenRawFirstThree
