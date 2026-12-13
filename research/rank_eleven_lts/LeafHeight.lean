import ArcBound

/-! Extend leaf coordinates to the remaining vertices by a minimum over walks. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {c : I → Fin 2}
  {g : ℕ} {v : ℕ → I}

def residue (g : ℕ) (h : 0<g) (a : ℕ) : Fin g := ⟨a%g,Nat.mod_lt _ h⟩

theorem residue_rep (h : 0<g) (i : Fin g) {a : ℕ} (u : Rep g i.val a) :
    residue g h a=i := by
  apply Fin.ext
  change a%g=i.val
  rcases u with rfl|rfl|rfl
  · exact Nat.mod_eq_of_lt i.isLt
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  · rw [two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem residue_adj (h : 0<g) {a b : ℕ} (e : a+1=b ∨ b+1=a) :
    Adj (residue g h a) (residue g h b) := by
  have one (x : ℕ) : x%g+1=(x+1)%g ∨ ((x+1)%g=0 ∧ x%g+1=g) := by
    rw [←Nat.mod_add_mod]
    have lt:=Nat.mod_lt x h
    by_cases sm : x%g+1<g
    · left; exact (Nat.mod_eq_of_lt sm).symm
    · right; rw [show x%g+1=g by omega,Nat.mod_self]; exact ⟨rfl,rfl⟩
  unfold Adj residue
  simp only
  rcases e with rfl|rfl
  · exact (one _).elim Or.inl (fun q=>Or.inr (Or.inr (Or.inr q)))
  · exact (one _).elim (fun q=>Or.inr (Or.inl q)) (fun q=>Or.inr (Or.inr (Or.inl q)))

set_option maxHeartbeats 1800000 in
theorem Ring.paintPiece (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {T : Finset I} (size : T.card+3≤g) (tree : TreeBound R c T)
    (ok : ∀ x∈T,∀ y∈T,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈T,∀ y∈T,R x y → Adj (f x) (f y)) ∧
      ∀ x∈T,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  have pos : 0<g:=by omega
  by_cases hit : ∃ o∈T,∃ i : Fin g,R o (v i.val)
  swap
  · refine ⟨fun x=>⟨(c x).val,by have := (c x).isLt; omega⟩,?_,?_⟩
    · intro x hx y hy e
      have a:=(c x).isLt
      have b:=(c y).isLt
      have ne : (c x).val≠(c y).val:=fun d => ok x hx y hy e (Fin.ext d)
      unfold Adj; simp only; omega
    · intro x hx j e
      exact (hit ⟨x,hx,j,e⟩).elim
  obtain ⟨o,ho,i,po⟩:=hit
  choose a rep lo hi pc using fun (x : I) (j : Fin g) =>
    reps h.odd i.isLt j.isLt (c x).val (c o).val
  let P (x : I) (m : ℕ) := ∃ y∈T,∃ j : Fin g,R y (v j.val) ∧
    ∃ n : ℕ,Road R c n y x ∧ m=a y j+n+1
  have opt (x : I) : ∃ m : ℕ,x∈T → P x m ∧ ∀ t,P x t → m≤t := by
    by_cases hx : x∈T
    · obtain ⟨z,l,b,d,_,r,p,_⟩:=tree o ho x hx o ho
      have ex : ∃ m,P x m:=⟨_,o,ho,i,po,_,r.cat (p.rev s),rfl⟩
      exact ⟨Nat.find ex,fun _=>⟨Nat.find_spec ex,fun t ht=>Nat.find_min' ex ht⟩⟩
    exact ⟨0,fun q=>(hx q).elim⟩
  choose H good using opt
  have par (x : I) (hx : x∈T) : (H x+(c x).val)%2=(i.val+g+(c o).val+1)%2 := by
    obtain ⟨y,_,j,_,n,p,eq⟩:=(good x hx).1
    have l:=pc y j
    have r:=p.2
    omega
  have upper (x : I) (hx : x∈T) (y : I) (hy : y∈T) (e : R x y) : H y≤H x+1 := by
    obtain ⟨t,ht,j,q,n,p,eq⟩:=(good x hx).1
    exact (good y hy).2 _ ⟨t,ht,j,q,_,p.cat (.one e (ok x hx y hy e)),by omega⟩
  refine ⟨fun x=>residue g pos (H x),?_,?_⟩
  · intro x hx y hy e
    have l:=upper x hx y hy e
    have r:=upper y hy x hx (s _ _ e)
    have b:=par x hx
    have d:=par y hy
    have ne : (c x).val≠(c y).val:=fun q=>ok x hx y hy e (Fin.ext q)
    have u:=(c x).isLt
    have w:=(c y).isLt
    exact residue_adj pos (by omega)
  intro x hx j q
  have ceiling:= (good x hx).2 (a x j+0+1) ⟨x,hx,j,q,0,.nil x,rfl⟩
  obtain ⟨y,hy,k,e,n,p,eq⟩:=(good x hx).1
  have r:=h.near s size tree ho hx hy i.isLt j.isLt k.isLt po q e
    (rep x j) (rep y k) (lo x j) (hi x j) (lo y k) (hi y k) (pc x j) (pc y k)
  have lower : a x j≤a y k+(n+2) := by
    by_cases lg : g≤n+2
    · omega
    exact h.across s j.isLt k.isLt q e (rep x j) (rep y k)
      ((pc x j).trans (pc y k).symm) (p.rev s) (by omega)
  have b:=par x hx
  have d:=pc x j
  have diff : H x+1=a x j ∨ a x j+1=H x:=by omega
  exact (residue_rep pos j (rep x j)) ▸ (show Adj (residue g pos (H x))
    (residue g pos (a x j)) from residue_adj pos diff)

#print axioms Ring.paintPiece
end LongReturns.OddProjection
