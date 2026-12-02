import TenMoves

/-! Convert the two exceptional physical fiber shapes to short-word certificates. -/
namespace TenMoves
open Finset
/-- Ordered physical pairs supplied by one- or two-letter mergers. -/
def baseEdges (c : I → I) : Finset Pair :=
  univ.filter (fun p => p.1 < p.2 ∧ extend c p.1 = extend c p.2)
noncomputable def allEdges {α : Type*} (c : I → I) (t : α → I → I) : Finset Pair := by
  classical
  exact univ.filter (fun p => ∃ a, p ∈ newEdges c (t a))

theorem base_counts : (baseEdges doubles).card = 5 ∧ (baseEdges uneven).card=6 := by decide

private theorem unordered_inj {P : Finset Pair} (ord : ∀ p∈P,p.1<p.2) :
    Set.InjOn (fun p : Pair => ({p.1,p.2} : Finset Point)) P := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
  have xy := ord _ hx
  have uv := ord _ hu
  change x<y at xy
  change u<v at uv
  have hc : ({x,y} : Finset Point) = {u,v} := h
  have h1 : x=u ∨ x=v := by have : x∈({u,v}:Finset Point) := hc ▸ (by simp); simpa using this
  have h2 : y=u ∨ y=v := by have : y∈({u,v}:Finset Point) := hc ▸ (by simp); simpa using this
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> try simp_all
  exact False.elim ((not_lt_of_gt (ord x y hx)) (ord y x hu))

/-- Directly constructs a fast-pair pool from raw rows if the local collision
union supplies three extra edges in the uniform case, or two in the uneven case. -/
theorem many_edges {α : Type*} (M : DFA α Point) (hs : M.IsSynchronizing)
    (u : List α) (ul : u.length ≤ 5) (ur : (univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (f : α) (c : I → I) (t : α → I → I)
    (entry : ∀ x y, extend c x=extend c y → M.step x f=M.step y f)
    (row : ∀ a x y, extend (t a) x=extend (t a) y →
        M.step (M.step x a) f=M.step (M.step y a) f)
    (size : 8 ≤ (baseEdges c).card + (allEdges c t).card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  classical
  let P := baseEdges c ∪ allEdges c t
  let edge (p : Pair) : Finset Point := {p.1,p.2}
  have source (p) (h : p ∈ allEdges c t) : ∃ a, p ∈ newEdges c (t a) := (mem_filter.mp h).2
  have dis : Disjoint (baseEdges c) (allEdges c t) := by
    apply disjoint_left.mpr; intro p h1 h2
    obtain ⟨a,h⟩ := source p h2
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp h1).2.2
  have ord (p) (h : p∈P) : p.1<p.2 := by
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2.1
    · obtain ⟨_,h⟩ := source p h
      exact (mem_filter.mp h).2.1
  have count : 8 ≤ (P.image edge).card := by
    rw [card_image_of_injOn (unordered_inj ord)]
    exact (card_union_of_disjoint dis) ▸ size
  refine OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.ten_pair_surplus M hs (by decide)
    u ul ur (P.image edge) 2 ?_ count ?_
  · intro U h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,card_pair (ne_of_lt (ord p hp))⟩
  · rintro U h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hp with b|a
    · have he := entry p.1 p.2 (mem_filter.mp b).2.2
      exact ⟨[f],by simp,by simp [edge,DFA.evalFrom_cons,he]⟩
    · obtain ⟨z,hz⟩ := source p a
      have he := row z p.1 p.2 (mem_filter.mp hz).2.2.2
      exact ⟨[z,f],by simp,by simp [edge,DFA.evalFrom_cons,he]⟩

/-- For an actual row, normalize by undoing the permutation it induces on the
representatives. The resulting values on the five extra points determine all
cross-fiber collisions. -/
def normTail {α : Type*} (M : DFA α Point) (c : I → I)
    (σ : α → Equiv.Perm I) (z : α) (i : I) : I :=
  (σ z).symm (extend c (M.step ⟨i.val+5,by omega⟩ z))
theorem row_normalizes {α : Type*} (M : DFA α Point) (c : I → I)
    (σ : α → Equiv.Perm I) (raw : ∀ z i, extend c (M.step (reps i) z)=σ z i)
    (z : α) (x : Point) :
    extend c (M.step x z) = σ z (extend (normTail M c σ z) x) := by
  by_cases h : x.val<5
  · have hrep : x = reps ⟨x.val,h⟩ := rfl
    exact hrep ▸ (by simpa using raw z ⟨x.val,h⟩)
  · have eq : (⟨x.val-5+5,by omega⟩ : Point)=x := Fin.ext (by dsimp;omega)
    simp [extend,h,normTail,eq]

#print axioms many_edges
#print axioms row_normalizes

/-- The normalized entries are computed from the actual original transition.
Given the physical pair at the last letter of the first singular return, either
the table already resets in 81 or every closed representative cut separates
the collision's two physical labels. -/
theorem raw_axis_dichotomy {α : Type*} (M : DFA α Point) (hs : M.IsSynchronizing)
    (u : List α) (ul : u.length ≤ 5) (ur : (univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (f : α) (c : I → I) (shape : c=doubles ∨ c=uneven)
    (entry : ∀ x y, extend c x=extend c y ↔ M.step x f=M.step y f)
    (one : ∀ z, Function.Injective (fun i => extend c (M.step (reps i) z)))
    (z : α) (x y : Point) (distinct : extend c x ≠ extend c y)
    (collide : M.step (M.step x z) f=M.step (M.step y z) f) :
    (∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 81) ∨
    ∀ side : I → Bool, (∃ i,side i=false) → (∃ j,side j=true) →
      (∀ a i, side (extend c (M.step (reps i) a))=side i) →
      side (extend c x) ≠ side (extend c y) := by
  classical
  let σ (a : α) : Equiv.Perm I := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (one a))
  have repRow (a i) : extend c (M.step (reps i) a) = σ a i := rfl
  let t := normTail M c σ
  have normalize := row_normalizes M c σ repRow
  let P := allEdges c t
  have incl (a : α) : newEdges c (t a) ⊆ P := by
    intro q h; exact mem_filter.mpr ⟨mem_univ _,a,h⟩
  by_cases sz : 8 ≤ (baseEdges c).card+P.card
  · left
    apply many_edges M hs u ul ur f c t (fun a b h => (entry a b).mp h) _ sz
    intro a x y h
    apply (entry _ _).mp
    exact (normalize a x).trans ((congrArg (σ a) h).trans (normalize a y).symm)
  right
  have small : (c=doubles ∧ P.card≤2) ∨ P.card≤1 := by
    rcases shape with rfl|rfl
    · left; refine ⟨rfl,?_⟩; rw [base_counts.1] at sz; omega
    · right; rw [base_counts.2] at sz; omega
  have hit : extend (t z) x=extend (t z) y := (σ z).injective
    ((normalize z x).symm.trans (((entry _ _).mpr collide).trans (normalize z y)))
  have ne : x ≠ y := fun h => distinct (congrArg (extend c) h)
  have existsEdge : ∃ q ∈ newEdges c (t z), axis c q=({extend c x,extend c y}:Axis) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h,distinct,hit⟩,rfl⟩
    · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,h,distinct.symm,hit.symm⟩,pair_comm _ _⟩
  obtain ⟨q,hq,hqaxis⟩ := existsEdge
  intro side lo hi pres heq
  obtain ⟨i,hi',j,hj',neq⟩ := common_axis_crosses M hs c σ t normalize (axis c q)
    (common_axis c t P incl small z q hq) side lo hi (fun a i => pres a i)
  rw [hqaxis,mem_insert,mem_singleton] at hi' hj'
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> simp_all

#print axioms raw_axis_dichotomy

end TenMoves
