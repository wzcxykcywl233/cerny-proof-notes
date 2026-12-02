import TenFiberLift

/-! A normalized transition row fixes the five image representatives. The other
five entries are arbitrary. The kernel estimates here apply to an arbitrary
alphabet: the rows' collision sets are pooled before testing their size. -/
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000
namespace TenMoves
open Finset
abbrev I := Fin 5
abbrev Point := Fin 10
abbrev Pair := Point × Point
abbrev Axis := Finset I

def extend (v : I → I) (x : Point) : I :=
  if h : x.val < 5 then ⟨x.val,h⟩ else v ⟨x.val-5,by omega⟩
def reps (x : I) : Point := ⟨x.val,by omega⟩
@[simp] theorem extend_rep (v : I → I) (x : I) : extend v (reps x) = x := by simp [extend,reps]
def doubles (i : I) : I := i
def uneven : I → I := ![1,2,3,4,4]
def axis (c : I → I) (q : Pair) : Axis := {extend c q.1, extend c q.2}
def newEdges (c t : I → I) : Finset Pair :=
  univ.filter (fun q => q.1 < q.2 ∧ extend c q.1 ≠ extend c q.2 ∧ extend t q.1 = extend t q.2)
/-- In the uniform case, crossing to any new axis contributes at least two
distinct pairs on that axis unless the inexpensive pool already has three. -/
def rowCondition (t : I → I) : Prop :=
  (newEdges doubles t).card ≤ 2 → ∀ q ∈ newEdges doubles t,
    ∃ p ∈ newEdges doubles t, p ≠ q ∧ axis doubles p = axis doubles q
private theorem local00 : ∀ a b c : I, rowCondition ![0,0,a,b,c] := by
  unfold rowCondition
  decide
private theorem local01 : ∀ a b c : I, rowCondition ![0,1,a,b,c] := by
  unfold rowCondition
  decide
private theorem local02 : ∀ a b c : I, rowCondition ![0,2,a,b,c] := by
  unfold rowCondition
  decide
private theorem local03 : ∀ a b c : I, rowCondition ![0,3,a,b,c] := by
  unfold rowCondition
  decide
private theorem local04 : ∀ a b c : I, rowCondition ![0,4,a,b,c] := by
  unfold rowCondition
  decide
private theorem local10 : ∀ a b c : I, rowCondition ![1,0,a,b,c] := by
  unfold rowCondition
  decide
private theorem local11 : ∀ a b c : I, rowCondition ![1,1,a,b,c] := by
  unfold rowCondition
  decide
private theorem local12 : ∀ a b c : I, rowCondition ![1,2,a,b,c] := by
  unfold rowCondition
  decide
private theorem local13 : ∀ a b c : I, rowCondition ![1,3,a,b,c] := by
  unfold rowCondition
  decide
private theorem local14 : ∀ a b c : I, rowCondition ![1,4,a,b,c] := by
  unfold rowCondition
  decide
private theorem local20 : ∀ a b c : I, rowCondition ![2,0,a,b,c] := by
  unfold rowCondition
  decide
private theorem local21 : ∀ a b c : I, rowCondition ![2,1,a,b,c] := by
  unfold rowCondition
  decide
private theorem local22 : ∀ a b c : I, rowCondition ![2,2,a,b,c] := by
  unfold rowCondition
  decide
private theorem local23 : ∀ a b c : I, rowCondition ![2,3,a,b,c] := by
  unfold rowCondition
  decide
private theorem local24 : ∀ a b c : I, rowCondition ![2,4,a,b,c] := by
  unfold rowCondition
  decide
private theorem local30 : ∀ a b c : I, rowCondition ![3,0,a,b,c] := by
  unfold rowCondition
  decide
private theorem local31 : ∀ a b c : I, rowCondition ![3,1,a,b,c] := by
  unfold rowCondition
  decide
private theorem local32 : ∀ a b c : I, rowCondition ![3,2,a,b,c] := by
  unfold rowCondition
  decide
private theorem local33 : ∀ a b c : I, rowCondition ![3,3,a,b,c] := by
  unfold rowCondition
  decide
private theorem local34 : ∀ a b c : I, rowCondition ![3,4,a,b,c] := by
  unfold rowCondition
  decide
private theorem local40 : ∀ a b c : I, rowCondition ![4,0,a,b,c] := by
  unfold rowCondition
  decide
private theorem local41 : ∀ a b c : I, rowCondition ![4,1,a,b,c] := by
  unfold rowCondition
  decide
private theorem local42 : ∀ a b c : I, rowCondition ![4,2,a,b,c] := by
  unfold rowCondition
  decide
private theorem local43 : ∀ a b c : I, rowCondition ![4,3,a,b,c] := by
  unfold rowCondition
  decide
private theorem local44 : ∀ a b c : I, rowCondition ![4,4,a,b,c] := by
  unfold rowCondition
  decide
theorem uniform_row (t : I → I) : rowCondition t := by
  have expand : t = ![t 0,t 1,t 2,t 3,t 4] := by funext i; fin_cases i <;> rfl
  rw [expand]
  generalize t 0 = i
  generalize t 1 = j
  fin_cases i <;> fin_cases j
  · exact local00 _ _ _
  · exact local01 _ _ _
  · exact local02 _ _ _
  · exact local03 _ _ _
  · exact local04 _ _ _
  · exact local10 _ _ _
  · exact local11 _ _ _
  · exact local12 _ _ _
  · exact local13 _ _ _
  · exact local14 _ _ _
  · exact local20 _ _ _
  · exact local21 _ _ _
  · exact local22 _ _ _
  · exact local23 _ _ _
  · exact local24 _ _ _
  · exact local30 _ _ _
  · exact local31 _ _ _
  · exact local32 _ _ _
  · exact local33 _ _ _
  · exact local34 _ _ _
  · exact local40 _ _ _
  · exact local41 _ _ _
  · exact local42 _ _ _
  · exact local43 _ _ _
  · exact local44 _ _ _
#print axioms uniform_row
/-- All inexpensive two-letter collisions share one block axis, uniformly over
the raw letters, once an arbitrary pool contains at most the stated number. -/
theorem common_axis {α : Type*} (c : I → I) (t : α → I → I) (pool : Finset Pair)
    (incl : ∀ a, newEdges c (t a) ⊆ pool)
    (small : (c = doubles ∧ pool.card ≤ 2) ∨ pool.card ≤ 1)
    (a : α) (q : Pair) (hq : q ∈ newEdges c (t a)) :
    ∀ b p, p ∈ newEdges c (t b) → axis c p = axis c q := by
  intro b p hp
  by_contra neq
  have diff : p ≠ q := fun h => neq (congrArg (axis c) h)
  have inq := incl a hq
  have inp := incl b hp
  rcases small with ⟨rfl,cap⟩ | cap
  · obtain ⟨r,hr,nr,ar⟩ := uniform_row (t a) ((card_le_card (incl a)).trans cap) q hq
    have dr : p ≠ r := by rintro rfl; exact neq ar
    have sub : ({p,r,q} : Finset Pair) ⊆ pool := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact inp
      · exact incl a hr
      · exact inq
    have k := card_le_card sub
    simp [dr,diff,nr] at k
    omega
  · have sub : ({p,q} : Finset Pair) ⊆ pool := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact inp
      · exact inq
    have k := card_le_card sub
    simp [diff] at k
    omega

theorem mover_axis {α : Type*} (c : I → I) (t : α → I → I) (K : Axis)
    (axes : ∀ a p, p ∈ newEdges c (t a) → axis c p=K) (a : α) (x : Point)
    (moves : extend (t a) x ≠ extend c x) :
    {extend c x, extend (t a) x} = (K : Finset I) := by
  let y := reps (extend (t a) x)
  have cy : extend c y = extend (t a) x := extend_rep _ _
  have ty : extend (t a) y = extend (t a) x := extend_rep _ _
  have ne : x ≠ y := by
    intro h
    exact moves (cy.symm.trans (congrArg (extend c) h.symm))
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h : (x,y) ∈ newEdges c (t a) := mem_filter.mpr ⟨mem_univ _,lt,cy ▸ moves.symm,ty.symm⟩
    simpa only [axis,cy] using axes a (x,y) h
  · have h : (y,x) ∈ newEdges c (t a) := mem_filter.mpr ⟨mem_univ _,lt,cy ▸ moves,ty⟩
    simpa only [axis,cy,Finset.pair_comm (extend (t a) x)] using axes a (y,x) h

/-- Synchronization forces the common axis to meet both sides of any nontrivial
cut preserved by the representative permutations. -/
theorem common_axis_crosses {α : Type*} (M : DFA α Point) (hs : M.IsSynchronizing)
    (c : I → I) (σ : α → Equiv.Perm I) (t : α → I → I)
    (row : ∀ a x, extend c (M.step x a) = σ a (extend (t a) x))
    (K : Axis) (axes : ∀ a p, p ∈ newEdges c (t a) → axis c p=K)
    (side : I → Bool) (lo : ∃ i, side i=false) (hi : ∃ i, side i=true)
    (pres : ∀ a i, side (σ a i)=side i) :
    ∃ i ∈ K, ∃ j ∈ K, side i ≠ side j := by
  by_contra! no
  have same (a) (x) : side (extend c (M.step x a))=side (extend c x) := by
    rw [row,pres]
    by_cases h : extend (t a) x=extend c x
    · rw [h]
    · have eq := mover_axis c t K axes a x h
      exact no _ (eq ▸ (by simp)) _ (eq ▸ (by simp))
  have stay (w : List α) (x) : side (extend c (M.evalFrom x w))=side (extend c x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact (ih (M.step x a)).trans (same a x)
  obtain ⟨w,q,hw⟩ := hs
  obtain ⟨i,hi'⟩ := lo
  obtain ⟨j,hj'⟩ := hi
  have x := stay w (reps i)
  have y := stay w (reps j)
  simp only [hw,extend_rep,hi',hj'] at x y
  simp [x] at y

#print axioms common_axis_crosses

end TenMoves
