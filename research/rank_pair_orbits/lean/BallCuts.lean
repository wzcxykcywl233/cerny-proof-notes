import PairCells

/-! A closed set at radius H forces at least H-k unused physical
states outside the union of all k-balls. -/
namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq Q] in
theorem ballInside (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    {X : Finset I} (xi : Invar M e c k X) :
    ball M e X k⊆pool c X := by
  intro q h
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp h
  exact mem_filter.mpr ⟨mem_univ _,(xi w wl i).mpr hi⟩

omit [DecidableEq Q] in
theorem ballProper (M : DFA α Q) (e : I→Q) (c : Q→I)
    (onto : Function.Surjective c) (k : ℕ)
    {X : Finset I} (xp : X≠univ) (xi : Invar M e c k X) :
    ball M e X k≠univ := by
  obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
  obtain ⟨q,eq⟩ := onto i
  intro all
  have p:=ballInside M e c k xi (show q∈ball M e X k from all ▸ mem_univ _)
  exact out (eq ▸ (mem_filter.mp p).2)

theorem growBall (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ) (xi : Invar M e c k X) :
    X.card+k≤(ball M e X k).card := by
  have g:=short_ball M reach (X.image e) (ball M e X k) (xn.image _) (ballProper M e c onto k xp xi) k (by
    intro q hq w wl
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
  rwa [card_image_of_injective _ ei] at g

omit [Fintype I] in
theorem ballSum (M : DFA α Q) (e : I→Q) (c : Q→I) (k : ℕ)
    {X Y Z : Finset I} (xi : Invar M e c k X) (yi : Invar M e c k Y)
    (dis : Disjoint X Y) (un : X∪Y=Z) :
    (ball M e X k).card+(ball M e Y k).card=(ball M e Z k).card := by
  have d : Disjoint (ball M e X k) (ball M e Y k) := by
    apply disjoint_left.mpr
    intro q x y
    exact disjoint_left.mp dis (mem_filter.mp (ballInside M e c k xi x)).2
      (mem_filter.mp (ballInside M e c k yi y)).2
  rw [←card_union_of_disjoint d]
  congr 1
  ext q
  rw [mem_union,ball_mem,ball_mem,ball_mem,←un]
  constructor
  · rintro (⟨i,h,w⟩|⟨i,h,w⟩)
    · exact ⟨i,mem_union.mpr (.inl h),w⟩
    exact ⟨i,mem_union.mpr (.inr h),w⟩
  rintro ⟨i,h,w⟩
  rcases mem_union.mp h with x|y
  · exact Or.inl ⟨i,x,w⟩
  exact Or.inr ⟨i,y,w⟩

omit [DecidableEq Q] in
theorem growAgain (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (xi : Invar M e c k X) :
    (ball M e X l).card+(k-l)≤(ball M e X k).card := by
  have bn : (ball M e X l).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  apply short_ball M reach (ball M e X l) _ bn (ballProper M e c onto k xp xi)
  intro q hq u ul
  obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
  exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w++u,by simp;omega,DFA.evalFrom_of_append _ _ _ _⟩

theorem cutCapacity (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (k H : ℕ) (kh : k≤H) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (closed : ∀ i∈X,∀ w : List α,w.length≤H → ret M e c w i∈X) :
    (ball M e univ k).card+(H-k)≤Fintype.card Q := by
  have xi : Invar M e c k X := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    exact fun i h g _ => closed i h g.val (g.property.trans kh)
  have yi : Invar M e c k Xᶜ := by intro w wl i;simp only [mem_compl,xi w wl i]
  have total:=ballSum M e c k xi yi disjoint_compl_right (union_compl X)
  have rest:=card_le_card (ballInside M e c k yi)
  have eq : pool c Xᶜ=(pool c X)ᶜ := by ext q;simp [pool]
  rw [eq,card_compl] at rest
  have bn : (ball M e X k).Nonempty := by
    obtain ⟨i,h⟩:=xn
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,h,[],by simp,rfl⟩⟩
  have pp : pool c X≠univ := by
    obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
    obtain ⟨q,eq⟩ := onto i
    intro all
    exact out (eq ▸ (mem_filter.mp (show q∈pool c X from all ▸ mem_univ _)).2)
  have ext:=short_ball M reach (ball M e X k) (pool c X) bn pp (H-k) (by
    intro q hq u ul
    obtain ⟨i,hi,w,wl,rfl⟩:=(ball_mem _ _ _ _ _).mp hq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using closed i hi (w++u) (by simp;omega))
  have cap:=(pool c X).card_le_univ
  omega

#print axioms growBall
#print axioms ballSum
#print axioms growAgain
#print axioms cutCapacity
end LongReturns.SplitWindow
