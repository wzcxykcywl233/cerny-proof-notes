import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Lift short representative mergers to disjoint Cartesian products of physical fibers. -/

namespace CernyFiberLift
open Finset
variable {Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [LinearOrder I]

def fiber (c : Q → I) (i : I) := univ.filter (fun q => c q = i)

omit [DecidableEq Q] [Fintype I] in
@[simp] theorem mem_fiber {c : Q → I} {i : I} {q : Q} : q ∈ fiber c i ↔ c q=i := by
  simp [fiber]

omit [Fintype Q] [Fintype I] in
private theorem ordered_ends (c : Q → I) {x y u v : Q}
    (xy : c x < c y) (uv : c u < c v) (e : ({x,y} : Finset Q) = {u,v}) :
    x=u ∧ y=v := by
  have hx0 : x ∈ ({u,v} : Finset Q) := by rw [←e]; simp
  have hx : x=u ∨ x=v := by simpa using hx0
  have hy0 : y ∈ ({u,v} : Finset Q) := by rw [←e]; simp
  have hy : y=u ∨ y=v := by simpa using hy0
  rcases hx with h|h <;> rcases hy with t|t <;> subst x <;> subst y
  · exact False.elim ((lt_irrefl _) xy)
  · exact ⟨rfl,rfl⟩
  · exact False.elim ((not_lt_of_gt uv) xy)
  · exact False.elim ((lt_irrefl _) xy)

def cross (c : Q → I) (p : I × I) : Finset (Finset Q) :=
  ((fiber c p.1) ×ˢ (fiber c p.2)).image (fun q => {q.1,q.2})

omit [Fintype I] in
private theorem unpack {c : Q → I} {p : I × I} {U : Finset Q} (h : U ∈ cross c p) :
    ∃ x y, c x=p.1 ∧ c y=p.2 ∧ ({x,y} : Finset Q)=U := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact ⟨x,y,mem_fiber.mp hx,mem_fiber.mp hy,rfl⟩

omit [Fintype I] in
theorem card_cross (c : Q → I) (p : I × I) (hp : p.1<p.2) :
    (cross c p).card = (fiber c p.1).card * (fiber c p.2).card := by
  unfold cross
  rw [card_image_of_injOn, card_product]
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  obtain ⟨h3,h4⟩ := mem_product.mp hu
  have hxy : c x<c y := (mem_fiber.mp h1) ▸ (mem_fiber.mp h2) ▸ hp
  have huv : c u<c v := (mem_fiber.mp h3) ▸ (mem_fiber.mp h4) ▸ hp
  obtain ⟨rfl,rfl⟩ := ordered_ends c hxy huv h
  rfl

def across (c : Q → I) (E : Finset (I × I)) := E.biUnion (cross c)

omit [Fintype I] in
theorem card_across (c : Q → I) (E : Finset (I × I)) (ord : ∀ p ∈ E, p.1<p.2) :
    (across c E).card = ∑ p ∈ E, (fiber c p.1).card * (fiber c p.2).card := by
  unfold across
  rw [card_biUnion]
  · exact sum_congr rfl (fun p hp => card_cross c p (ord p hp))
  · intro p hp q hq ne
    apply disjoint_left.mpr
    intro U hU hV
    obtain ⟨x,y,hx,hy,e⟩ := unpack hU
    obtain ⟨u,v,hu,hv,t⟩ := unpack hV
    obtain ⟨rfl,rfl⟩ := ordered_ends c (hx ▸ hy ▸ ord p hp) (hu ▸ hv ▸ ord q hq) (e.trans t.symm)
    exact ne (Prod.ext (hx.symm.trans hu) (hy.symm.trans hv))

def inside (c : Q → I) : Finset (Finset Q) :=
  univ.biUnion (fun i => (fiber c i).powersetCard 2)

theorem card_inside (c : Q → I) :
    (inside c).card = ∑ i, ((fiber c i).card.choose 2) := by
  unfold inside
  rw [card_biUnion]
  · simp only [card_powersetCard]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro U hi hj
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hi
    have hn : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨q,hq⟩ := hn
    exact ne ((mem_fiber.mp (sub hq)).symm.trans (mem_fiber.mp ((mem_powersetCard.mp hj).1 hq)))

theorem separated (c : Q → I) (E : Finset (I × I)) (ord : ∀ p ∈ E, p.1<p.2) :
    Disjoint (inside c) (across c E) := by
  apply disjoint_left.mpr
  intro U hi ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hi
  obtain ⟨p,hp,hU⟩ := mem_biUnion.mp ha
  obtain ⟨x,y,hx,hy,e⟩ := unpack hU
  have sub := (mem_powersetCard.mp hi).1
  have h1 : c x=i := mem_fiber.mp (sub (e ▸ (by simp : x∈({x,y}:Finset Q))))
  have h2 : c y=i := mem_fiber.mp (sub (e ▸ (by simp : y∈({x,y}:Finset Q))))
  exact (ne_of_lt (ord p hp)) (hx.symm.trans (h1.trans (h2.symm.trans hy)))

/-- The multiplication and binomial terms count actual disjoint unordered pairs.
Each pair has a merging word with the stated length in original letters. -/
theorem fiber_pair_pool {α : Type*} (M : DFA α Q) (a : α) (c : Q → I) (e : I → Q)
    (entry : ∀ q, M.step q a=e (c q)) (E : Finset (I × I)) (ord : ∀ p ∈ E, p.1<p.2)
    (k : ℕ) (merges : ∀ p ∈ E, ∃ w : List α, w.length ≤ k ∧ M.evalFrom (e p.1) w=M.evalFrom (e p.2) w) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      P.card = (∑ i, (fiber c i).card.choose 2) + ∑ p ∈ E, (fiber c p.1).card * (fiber c p.2).card ∧
      ∀ U ∈ P, ∃ t : List α, t.length ≤ k+1 ∧ (U.image (fun q => M.evalFrom q t)).card ≤ 1 := by
  let P := inside c ∪ across c E
  refine ⟨P,?_,?_,?_⟩
  · intro U hU
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rcases mem_union.mp hU with h|h
    · obtain ⟨_,_,hs⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp hs).2
    · obtain ⟨p,hp,hs⟩ := mem_biUnion.mp h
      obtain ⟨x,y,hx,hy,rfl⟩ := unpack hs
      apply card_pair
      intro e
      exact (ne_of_lt (ord p hp)) (hx.symm.trans ((congrArg c e).trans hy))
  · exact (card_union_of_disjoint (separated c E ord)).trans (by rw [card_inside,card_across c E ord])
  · intro U hU
    rcases mem_union.mp hU with h|h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      have sub := (mem_powersetCard.mp hi).1
      refine ⟨[a],by simp,card_le_one.mpr ?_⟩
      rintro _ hx _ hy
      obtain ⟨x,hxU,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hyU,rfl⟩ := mem_image.mp hy
      simp [DFA.evalFrom_cons,entry,mem_fiber.mp (sub hxU),mem_fiber.mp (sub hyU)]
    · obtain ⟨p,hp,hs⟩ := mem_biUnion.mp h
      obtain ⟨x,y,hx,hy,rfl⟩ := unpack hs
      obtain ⟨w,hw,eq⟩ := merges p hp
      refine ⟨a::w,by simpa using hw,?_⟩
      simp [DFA.evalFrom_cons,entry,hx,hy,eq]

#print axioms fiber_pair_pool
end CernyFiberLift
namespace CernyFiberLift
open Finset

/-- Apply the checked ten-state reserve theorem directly with fiber-size data. -/
theorem ten_from_fiber_sum {α Q I : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype I] [LinearOrder I] (M : DFA α Q) (hs : M.IsSynchronizing)
    (hn : Fintype.card Q=10) (u : List α) (hl : u.length≤5)
    (hu : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (a : α) (c : Q → I) (e : I → Q) (entry : ∀ q, M.step q a=e (c q))
    (E : Finset (I × I)) (ord : ∀ p ∈ E, p.1<p.2) (k : ℕ)
    (merges : ∀ p ∈ E, ∃ w : List α, w.length≤k ∧ M.evalFrom (e p.1) w=M.evalFrom (e p.2) w)
    (reserve : (k+1)+6 ≤ (∑ i, (fiber c i).card.choose 2) +
       ∑ p ∈ E, (fiber c p.1).card*(fiber c p.2).card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  obtain ⟨P,sub,sz,short⟩ := fiber_pair_pool M a c e entry E ord k merges
  exact OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.ten_pair_surplus
    M hs hn u hl hu P (k+1) sub (sz ▸ reserve) short

#print axioms ten_from_fiber_sum
end CernyFiberLift
namespace CernyFiberLift

/-- Every represented edge that can reach a fixed edge in an e-state menu
has an original merging word of length L*(e-1)+F. The represented edge
may change orientation when executing an input word corresponding to a menu action. -/
theorem orbit_to_cheap_edge {α β Q T : Type*} [Fintype T] [DecidableEq T]
    (M : DFA α Q) (A : DFA β T) (l r : T → Q) (raw : β → List α)
    (L F : ℕ) (price : ∀ b, (raw b).length ≤ L)
    (step : ∀ s b, (M.evalFrom (l s) (raw b)=l (A.step s b) ∧
          M.evalFrom (r s) (raw b)=r (A.step s b)) ∨
         (M.evalFrom (l s) (raw b)=r (A.step s b) ∧
          M.evalFrom (r s) (raw b)=l (A.step s b)))
    (dest : T) (t : List α) (ht : t.length≤F)
    (hmerge : M.evalFrom (l dest) t=M.evalFrom (r dest) t)
    (s : T) (reaches : ∃ v : List β, A.evalFrom s v=dest) :
    ∃ w : List α, w.length≤L*(Fintype.card T-1)+F ∧ M.evalFrom (l s) w=M.evalFrom (r s) w := by
  let D := Finset.univ.erase dest
  obtain ⟨z,hz⟩ := reaches
  have he : ∃ z : List β, A.evalFrom s z ∉ D := ⟨z,by simp [D,hz]⟩
  obtain ⟨v,out,small⟩ :=
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_exit A s D he
  have hit : A.evalFrom s v=dest := by simpa [D] using out
  have length_v : v.length ≤ Fintype.card T-1 := by simpa [D] using small
  have transport (u : List β) (x : T) (ends : A.evalFrom x u=dest) :
      ∃ w : List α, w.length≤L*u.length+F ∧ M.evalFrom (l x) w=M.evalFrom (r x) w := by
    induction u generalizing x with
    | nil =>
      have hx : x=dest := by simpa using ends
      exact ⟨t,by simpa using ht,by simpa [hx] using hmerge⟩
    | cons b rest ih =>
      obtain ⟨suffix,hs,h⟩ := ih (A.step x b) (by simpa using ends)
      refine ⟨raw b ++ suffix,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        have hb := price b
        omega
      · rcases step x b with hh|hh
        · simpa only [DFA.evalFrom_of_append,hh.1,hh.2] using h
        · simpa only [DFA.evalFrom_of_append,hh.1,hh.2] using h.symm
  obtain ⟨w,hw,h⟩ := transport v s hit
  exact ⟨w,hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L length_v) F),h⟩

#print axioms orbit_to_cheap_edge
end CernyFiberLift
namespace CernyFiberLift
open Finset

/-- Compose the orbit travel bound and the fiber count in the ten-state case. -/
theorem ten_from_pair_orbit {α β Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    [LinearOrder I] (M : DFA α Q) (hs : M.IsSynchronizing) (hn : Fintype.card Q=10)
    (u : List α) (hl : u.length≤5) (hu : (univ.image (fun q => M.evalFrom q u)).card≤4)
    (a : α) (c : Q → I) (e : I → Q) (entry : ∀ q, M.step q a=e (c q))
    (E : Finset (I × I)) (ord : ∀ p ∈ E, p.1<p.2)
    (A : DFA β {p // p ∈ E}) (raw : β → List α) (price : ∀ b, (raw b).length≤3)
    (step : ∀ p b, let q := A.step p b
      (M.evalFrom (e p.val.1) (raw b)=e q.val.1 ∧ M.evalFrom (e p.val.2) (raw b)=e q.val.2) ∨
      (M.evalFrom (e p.val.1) (raw b)=e q.val.2 ∧ M.evalFrom (e p.val.2) (raw b)=e q.val.1))
    (dest : {p // p ∈ E}) (t : List α) (ht : t.length≤4)
    (hmerge : M.evalFrom (e dest.val.1) t=M.evalFrom (e dest.val.2) t)
    (reach : ∀ p, ∃ v, A.evalFrom p v=dest)
    (reserve : 3*(E.card-1)+11 ≤ (∑ i, (fiber c i).card.choose 2) +
       ∑ p ∈ E, (fiber c p.1).card * (fiber c p.2).card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  apply ten_from_fiber_sum M hs hn u hl hu a c e entry E ord (3*(E.card-1)+4)
  · intro p hp
    have x := orbit_to_cheap_edge M A (fun i => e i.val.1) (fun i => e i.val.2)
      raw 3 4 price step dest t ht hmerge ⟨p,hp⟩ (reach ⟨p,hp⟩)
    simpa using x
  · omega

#print axioms ten_from_pair_orbit
end CernyFiberLift
