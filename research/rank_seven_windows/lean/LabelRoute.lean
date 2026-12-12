import OrbitWindow

/-! Lift local moves to the original alphabet, keeping the actual
configuration from one compression to the next. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth ChromaticFive
variable {α Q I γ : Type} [Fintype I] [DecidableEq I]

def fee {k : ℕ} (u : Letter α k) := u.val.length+1

omit [Fintype I] [DecidableEq I] in
theorem realize (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (k : ℕ) (w : List (Letter α k)) :
    ∃ z : List α,z.length≤cost fee w ∧ ∀ i,M.evalFrom (e i) z=e ((action M e c k).evalFrom i w) := by
  induction w with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨z,zl,hz⟩:=ih
    refine ⟨(b.val++[a])++z,by simp [fee] at zl ⊢;omega,?_⟩
    intro i
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.evalFrom (M.step (M.evalFrom (e i) b.val) a) z=_
    rw [entry,hz];rfl

/-- Every j-element subset can cover a collapsed pair using the given cost.
The whole word returns to the labelled image. -/
def Turn (M : DFA α Q) (e : I→Q) (j B : ℕ) : Prop :=
  ∀ X : Finset I,X.card=j → ∃ (w : List α) (f : I→I),w.length≤B ∧
    (∀ i,M.evalFrom (e i) w=e (f i)) ∧ ∃ i∈X,∃ l∈X,i≠l ∧ f i=f l

theorem fromAvoid (M : DFA α Q) (e : I→Q) (D : DFA γ I)
    (p : γ→ℕ) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (raw : ∀ w : List γ,∃ z : List α,z.length≤cost p w ∧ ∀ i,M.evalFrom (e i) z=e (D.evalFrom i w))
    (h : List α) (s : I→I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y)
    (j B : ℕ) (avoid : ∀ H : Finset I,H.card=Fintype.card I-j →
      ∃ w : List γ,cost p w≤B ∧ Disjoint (H.image (fun i => D.evalFrom i w)) ({x,y}:Finset I)) :
    Turn M e j (B+h.length) := by
  classical
  intro X xc
  obtain ⟨w,wl,free⟩:=avoid Xᶜ (by rw [card_compl,xc])
  have inj : Function.Injective (fun i => D.evalFrom i w) := by
    clear wl free
    induction w with
    | nil => exact Function.injective_id
    | cons b w ih => exact ih.comp (perm b)
  have onto := Finite.surjective_of_injective inj
  obtain ⟨i,hi⟩:=onto x
  obtain ⟨l,hl⟩:=onto y
  change D.evalFrom i w=x at hi
  change D.evalFrom l w=y at hl
  have inside (i : I) (m : D.evalFrom i w∈({x,y}:Finset I)) : i∈X := by
    by_contra out
    exact disjoint_left.mp free (mem_image_of_mem _ (mem_compl.mpr out)) m
  obtain ⟨z,zl,hz⟩:=raw w
  refine ⟨z++h,fun i => s (D.evalFrom i w),by rw [List.length_append];omega,
    fun i => by rw [DFA.evalFrom_of_append,hz,gate],i,inside i (by simp [hi]),l,
    inside l (by simp [hl]),fun eq => xy (by rw [←hi,←hl,eq]),?_⟩
  simp only [hi,hl,hit]

omit [Fintype I] in
theorem continueAt (M : DFA α Q) (e : I→Q) (j B : ℕ) (pos : 0<j)
    (turn : Turn M e j B) (z : List α) (X : Finset I) (size : X.card≤j)
    (lands : ∀ q,∃ i∈X,M.evalFrom q z=e i) :
    ∃ w : List α,∃ Y : Finset I,w.length≤z.length+B ∧ Y.card≤j-1 ∧
      ∀ q,∃ i∈Y,M.evalFrom q w=e i := by
  classical
  by_cases eq : X.card=j
  swap
  · exact ⟨z,X,by omega,by omega,lands⟩
  obtain ⟨u,f,ul,act,i,hi,l,hl,ne,hit⟩:=turn X eq
  have red : (X.image f).card<X.card := by
    by_contra! bad
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le bad) hi hl hit)
  refine ⟨z++u,X.image f,by rw [List.length_append];omega,by omega,?_⟩
  intro q
  obtain ⟨p,hp,hq⟩:=lands q
  exact ⟨_,mem_image_of_mem _ hp,by rw [DFA.evalFrom_of_append,hq,act]⟩

theorem prefixCost [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (nI : 3≤Fintype.card I)
    (h : List α) (s : I→I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) (B C : ℕ)
    (one : Turn M e (Fintype.card I-1) B) (two : Turn M e (Fintype.card I-2) C) :
    ∃ z : List α,z.length≤1+h.length+B+C ∧
      (univ.image (fun q => M.evalFrom q z)).card≤Fintype.card I-3 := by
  classical
  have low : (univ.image s).card≤Fintype.card I-1 := by
    have up:=(univ.image s).card_le_univ
    by_contra! fail
    have eq : (univ.image s).card=(univ : Finset I).card := by rw [card_univ];omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  obtain ⟨w,X,wl,xc,lands⟩:=continueAt M e _ _ (by omega) one (a::h) _ low
    (fun q => ⟨_,mem_image_of_mem s (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  obtain ⟨z,Y,zl,yc,done⟩:=continueAt M e _ _ (by omega) two w X (by omega) lands
  have sub : univ.image (fun q => M.evalFrom q z) ⊆ Y.image e := by
    intro q hq
    obtain ⟨r,_,rfl⟩:=mem_image.mp hq
    obtain ⟨i,hi,hit⟩:=done r
    exact mem_image.mpr ⟨i,hi,hit.symm⟩
  rw [List.length_cons] at wl
  exact ⟨z,by omega,(card_le_card sub).trans (card_image_le.trans (by omega))⟩

end LongReturns.OrbitWindow


/- The section 52 matching proof only needs the local edge bound on the image. -/
namespace LongReturns.LowWord
open Finset ChromaticFive CommonCore
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem localPrice (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r : ℕ) (lo : 2≤k) (lt : k<r) (high : r≤2*k)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.evalFrom q b=e (c q))
    (onto : Function.Surjective c)
    (B : ℕ) (turn : OrbitWindow.Turn M e (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-min (k-1) (2*k+1-r))) := by
  classical
  let R (i j : Fin r) := Cheap M B (e i) (e j)
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,j,hj,ne,eq⟩:=turn Y sz
    exact ind _ (sub hi) _ (sub hj) ne ⟨w,wl,by rw [act,act,eq]⟩
  let C := univ.filter (fun i : Fin r => ∀ X : Finset (Fin r),X.card=k → Independent R X → i∈X)
  by_cases wide : min (k-1) (2*k+1-r) ≤ C.card
  · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq wide
    rw [←sz]
    apply stepMany M hs B k r lo b e c entry onto T (card_pos.mp (by omega)) (by omega)
    intro x hx g gi hard
    have ind : Independent R (univ.image g) := by
      intro i hi j hj ne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact hard u v (fun eq => ne (congrArg g eq))
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp (sub hx)).2 _
      (by rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]) ind)
    exact ⟨i,hi⟩
  obtain ⟨u,hu⟩ : ∃ i,i∉C := by
    by_contra! full
    have eq : C=univ := eq_univ_of_forall full
    rw [eq,card_univ,Fintype.card_fin] at wide;omega
  have witness (i : Fin r) (hi : i∉C) : ∃ X : Finset (Fin r), X.card=k ∧ Independent R X ∧ i∉X := by
    by_contra! no
    exact hi (mem_filter.mpr ⟨mem_univ _,no⟩)
  obtain ⟨A,ac,ai,_⟩ := witness u hu
  let D := A\C
  have sub : C⊆A := fun i hi => (mem_filter.mp hi).2 _ ac ai
  have dc : D.card=k-C.card := by rw [show D=A\C from rfl,card_sdiff_of_subset sub,ac]
  have side : D⊆A := sdiff_subset
  obtain ⟨f,fi,hf⟩ := localMatch R (fun _ _ h => Cheap.symm h) k cap D
    (fun x hx y hy ne => ai x (side hx) y (side hy) ne)
    (fun x hx => witness x (mem_sdiff.mp hx).2)
  have dis : Disjoint A (univ.image f) := by
    apply disjoint_left.mpr
    intro j ja jf
    obtain ⟨x,_,rfl⟩ := mem_image.mp jf
    exact ai _ (side x.property) _ ja (hf x).1 (hf x).2
  have cover : A∪univ.image f=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_coe,ac,dc]
    omega
  have owner (i : Fin r) : ∃ x : A,i=x.val ∨ ∃ d : D,d.val=x.val ∧ f d=i := by
    rcases mem_union.mp (show i∈A∪univ.image f from cover ▸ mem_univ _) with h|h
    · exact ⟨⟨i,h⟩,.inl rfl⟩
    obtain ⟨d,_,eq⟩ := mem_image.mp h
    exact ⟨⟨d.val,side d.property⟩,.inr ⟨d,rfl,eq⟩⟩
  choose g own using owner
  let iy : A ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ac])
  have ok (i j : Fin r) (eq : iy (g i)=iy (g j)) : R i j := by
    have val := congrArg Subtype.val (iy.injective eq)
    rcases own i with h|⟨x,h,fx⟩ <;> rcases own j with t|⟨y,t,fy⟩
    · rw [show i=j from h.trans (val.trans t.symm)];exact Cheap.refl _ _ _
    · rw [show i=y.val from h.trans (val.trans t.symm),←fy];exact (hf y).2
    · rw [show j=x.val from t.trans (val.symm.trans h.symm),←fx];exact Cheap.symm (hf x).2
    · have same : x=y := Subtype.ext (h.trans (val.trans t.symm))
      rw [←fx,←fy,same];exact Cheap.refl _ _ _
  have hit := ChromaticFourTail.step M hs lo e b c entry (fun i => iy (g i)) B ok
  intro t ti
  obtain ⟨i,j,ne,w,wl,eff⟩ := hit t ti
  have size : r≤Fintype.card Q := by simpa using Fintype.card_le_of_surjective c onto
  exact ⟨i,j,ne,w,by omega,eff⟩

#print axioms localPrice
end LongReturns.LowWord
