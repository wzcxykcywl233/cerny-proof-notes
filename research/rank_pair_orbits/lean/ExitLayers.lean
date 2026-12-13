import FastHole

/-! A shortest exit carrying both labels forces two distinct physical
states per layer up to the permutation radius, then one per layer. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem exitLayers (M : DFA α Q) (e : I→Q) (c : Q→I)
    (B : Finset I) (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (t : List α) (tl : k<t.length)
    (stay : ∀ u : List α,u.length<t.length → ∀ i∈B,ret M e c u i∈B)
    (leave : ∀ i∈B,ret M e c t i∉B) :
    B.card+k*B.card≤(ball M e B k).card := by
  have grow (j : ℕ) (jk : j<k) : (ball M e B j).card+B.card≤(ball M e B (j+1)).card := by
    let f (i : I):=M.evalFrom (e i) (t.take (j+1))
    have vl : (t.take (j+1)).length≤k := by simp;omega
    have fi : Function.Injective f := fun _ _ h => perm _ vl (congrArg c h)
    have free : Disjoint (ball M e B j) (B.image f) := by
      apply disjoint_left.mpr
      intro q small next
      obtain ⟨i,hi,rfl⟩:=mem_image.mp next
      obtain ⟨z,hz,w,wl,eq⟩:=(ball_mem _ _ _ _ _).mp small
      have len : (w++t.drop (j+1)).length<t.length:=by simp;omega
      have ok:=stay _ len z hz
      change c (M.evalFrom (e z) (w++t.drop (j+1)))∈B at ok
      rw [DFA.evalFrom_of_append,eq] at ok
      dsimp [f] at ok
      rw [←DFA.evalFrom_of_append,List.take_append_drop] at ok
      exact leave i hi ok
    have incl : ball M e B j ∪ B.image f ⊆ ball M e B (j+1) := by
      intro q h
      rcases mem_union.mp h with old|new
      · obtain ⟨i,hi,v,vl,eq⟩:=(ball_mem _ _ _ _ _).mp old
        exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,v,by omega,eq⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp new
        exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,_,List.length_take_le _ _,rfl⟩
    have total:=card_le_card incl
    rwa [card_union_of_disjoint free,card_image_of_injective _ fi] at total
  have count (j : ℕ) (jk : j≤k) : B.card+j*B.card≤(ball M e B j).card := by
    induction j with
    | zero =>
      have ei : Function.Injective e:=fun _ _ h => perm [] (by simp) (congrArg c h)
      have map : B.image e⊆ball M e B 0 := by
        intro q h
        obtain ⟨i,hi,rfl⟩:=mem_image.mp h
        exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,[],by simp,rfl⟩
      simpa [card_image_of_injective _ ei] using card_le_card map
    | succ j ih =>
      have a:=ih (by omega)
      have b:=grow j (by omega)
      rw [Nat.succ_mul];omega
  exact count k le_rfl

theorem exitPool (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (B : Finset I) (bn : B.Nonempty) (bp : B≠univ) (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (t : List α) (tl : k<t.length)
    (stay : ∀ u : List α,u.length<t.length → ∀ i∈B,ret M e c u i∈B)
    (leave : ∀ i∈B,ret M e c t i∉B) :
    B.card+k*B.card+(t.length-1-k)≤(pool c B).card := by
  have price:=exitLayers M e c B k perm t tl stay leave
  have pos : (ball M e B k).Nonempty:=by
    obtain ⟨x,xh⟩:=bn
    exact ⟨e x,(ball_mem _ _ _ _ _).mpr ⟨x,xh,[],by simp,rfl⟩⟩
  have proper : pool c B≠univ:=by
    obtain ⟨i,out⟩ : ∃ i,i∉B := by by_contra! h; exact bp (eq_univ_of_forall h)
    obtain ⟨q,eq⟩:=onto i
    intro all
    have := (mem_filter.mp (show q∈pool c B from all ▸ mem_univ _)).2
    exact out (eq ▸ this)
  have ext:=short_ball M reach (ball M e B k) (pool c B) pos proper (t.length-1-k) (by
    intro q hq u ul
    obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h:=stay (w++u) (by simp;omega) i hi
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using h)
  omega

#print axioms exitLayers
#print axioms exitPool
end LongReturns.Row56
