import EdgeOrbitSix

/-! Every independent triple in a regular graph on six vertices has an
independent complement. At degree at least two these are the only two
independent triples. At degree one the three matching blocks give a coloring. -/
namespace RegularSixEdges
open Finset SixReturnMotion EdgeOrbitSix

def Adj (E : Family) (x y : I) := x≠y ∧ ({x,y}:Edge)∈E
noncomputable def nb (E : Family) (x : I) : Edge := by
  classical
  exact univ.filter (Adj E x)
def Indep (E : Family) (T : Edge) := ∀ x∈T,∀ y∈T,¬Adj E x y

theorem mem_nb (E : Family) (x y : I) : y∈nb E x ↔ Adj E x y := by
  classical
  simp [nb]
theorem symm {E : Family} {x y : I} : Adj E x y ↔ Adj E y x := by simp [Adj,ne_comm,Finset.pair_comm]
theorem action_adj (A : Set Perm) (K : Edge) (b : A) (x y : I) :
    Adj (orbitEdges A K) (b.val x) (b.val y) ↔ Adj (orbitEdges A K) x y := by
  have inv := back_iff K b ({b.val x,b.val y}:Edge)
  have eq : back b ({b.val x,b.val y}:Edge)={x,y} := by simp [push,back]
  simp only [Adj,b.val.injective.ne_iff,←inv,eq]

theorem regular (A : Set Perm) (K : Edge) (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j) :
    ∃ d,∀ x,(nb (orbitEdges A K) x).card=d := by
  let E := orbitEdges A K
  have step (i : I) (b : A) : (nb E (b.val i)).card=(nb E i).card := by
    have e : nb E (b.val i)=(nb E i).image b.val := by
      ext j
      rw [mem_nb]
      constructor
      · intro h
        refine mem_image.mpr ⟨b.val.symm j,(mem_nb _ _ _).mpr ?_,b.val.apply_symm_apply _⟩
        exact (action_adj A K b i (b.val.symm j)).mp (by simpa using h)
      · rintro h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact (action_adj A K b i q).mpr ((mem_nb _ _ _).mp hq)
    rw [e,card_image_of_injective _ b.val.injective]
  have seq (w : List A) (i : I) : (nb E ((action A).evalFrom i w)).card=(nb E i).card := by
    induction w generalizing i with
    | nil => rfl
    | cons b w ih => exact (ih (b.val i)).trans (step i b)
  refine ⟨(nb E 0).card,?_⟩
  intro i
  obtain ⟨w,eq⟩ := reach 0 i
  exact eq ▸ seq w 0

theorem indep_iff (E : Family) (valid : ∀ U∈E,U.card=2) (T : Edge) :
    Indep E T ↔ ¬∃ U∈E,U⊆T := by
  constructor
  · rintro h ⟨U,hu,ut⟩
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (valid U hu)
    exact h x (ut (by simp)) y (ut (by simp)) ⟨ne,hu⟩
  · intro h x hx y hy adj
    exact h ⟨{x,y},adj.2,by simp [insert_subset_iff,hx,hy]⟩

theorem opposing (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (T : Edge)
    (tr : T.card=3) (free : Indep E T) :
    ∀ x y,Adj E x y → (x∈T ↔ y∉T) := by
  classical
  have tc : Tᶜ.card=3 := by rw [card_compl,tr,Fintype.card_fin]
  have cover (x : I) (hx : x∈T) : Tᶜ.filter (Adj E x)=nb E x := by
    ext y;simp only [mem_filter,mem_compl,mem_nb,and_iff_right_iff_imp]
    exact fun adj hy => free x hx y hy adj
  have inC (x : I) : T.filter (Adj E x)⊆nb E x := by
    intro t ht;exact (mem_nb _ _ _).mpr (mem_filter.mp ht).2
  have cross : (∑ x∈T,(Tᶜ.filter (Adj E x)).card)=∑ y∈Tᶜ,(T.filter (Adj E y)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro y _
    apply sum_congr rfl;intro x _
    rw [symm (E:=E) (x:=x) (y:=y)]
  have l : (∑ x∈T,(Tᶜ.filter (Adj E x)).card)=3*d := by
    calc
      _=∑ _x∈T,d := sum_congr rfl (fun x hx => by rw [cover x hx,reg])
      _=_ := by simp [tr]
  have r : ∀ x∈Tᶜ, T.filter (Adj E x)=nb E x := by
    intro x hx
    apply eq_of_subset_of_card_le (inC x)
    by_contra! small
    have less := sum_lt_sum (s:=Tᶜ) (f:=fun y => (T.filter (Adj E y)).card) (g:=fun _ => d)
      (fun y _ => (card_le_card (inC y)).trans (reg y).le) ⟨x,hx,small.trans_eq (reg x)⟩
    rw [←cross,l] at less;simp [tc] at less
  intro x y h
  constructor
  · exact fun hx hy => free x hx y hy h
  · intro no
    by_contra outside
    have h' := (mem_nb E x y).mpr h
    rw [←r x (mem_compl.mpr outside)] at h'
    exact no (mem_filter.mp h').1

theorem only_sides (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (many : 2≤d)
    (T V : Edge) (tc : T.card=3) (vc : V.card=3) (ft : Indep E T) (fv : Indep E V) : V=T ∨ V=Tᶜ := by
  classical
  have oppT := opposing E d reg T tc ft
  have oppV := opposing E d reg V vc fv
  have tcomp : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  have same (x : I) (hx : x∈T) (y : I) (hy : y∈T) : x∈V ↔ y∈V := by
    have sub (z : I) (hz : z∈T) : nb E z⊆Tᶜ := fun t ht => mem_compl.mpr ((oppT _ _ ((mem_nb _ _ _).mp ht)).mp hz)
    have inter : ((nb E x)∩(nb E y)).Nonempty := by
      by_contra! empty
      have up := card_le_card (union_subset (sub x hx) (sub y hy))
      have both := card_union_add_card_inter (nb E x) (nb E y)
      rw [empty,card_empty,reg,reg] at both;omega
    obtain ⟨t,ht⟩ := inter
    exact (oppV _ _ ((mem_nb _ _ _).mp (mem_inter.mp ht).1)).trans
      (oppV _ _ ((mem_nb _ _ _).mp (mem_inter.mp ht).2)).symm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  by_cases h : x∈V
  · exact Or.inl (eq_of_subset_of_card_le (fun y hy => (same x hx y hy).mp h) (by omega)).symm
  · apply Or.inr
    apply eq_of_subset_of_card_le _ (by omega)
    intro y hy;apply mem_compl.mpr
    exact fun yt => h ((same x hx y yt).mpr hy)

#print axioms opposing
#print axioms only_sides
end RegularSixEdges
