import Mathlib
import FormalConjecturesForMathlib.Computability.DFA

/-! The kernel graph argument of Rystsov and Araújo–Cameron, formulated for
positive permutation words and one gate. Point transitivity, connectivity
of this gate's kernel orbital and rank defect one suffice. -/
namespace DefectOneConnectivity
open Finset

def withGate {α J : Type*} (D : DFA α J) (s : J → J) : DFA (Option α) J where
  start := D.start
  step i z := match z with
    | none => s i
    | some a => D.step i a
  accept := D.accept

theorem regularNeighbors {α J : Type*} [Fintype J] [DecidableEq J] (D : DFA α J)
    (injective : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List α,D.evalFrom i w=j) (nb : J → Finset J)
    (stable : ∀ i a,(nb i).image (fun j => D.step j a)⊆nb (D.step i a)) :
    ∀ i j,(nb i).card=(nb j).card := by
  have mono (i : J) (w : List α) : (nb i).card≤(nb (D.evalFrom i w)).card := by
    induction w generalizing i with
    | nil => exact le_rfl
    | cons a w ih =>
      have m := card_le_card (stable i a)
      rw [card_image_of_injective _ (injective a)] at m
      exact m.trans (ih _)
  intro i j
  obtain ⟨w,eq⟩ := reach i j
  obtain ⟨z,eq'⟩ := reach j i
  exact le_antisymm (eq ▸ mono i w) (eq' ▸ mono j z)

theorem merge {α J : Type*} [Fintype J] [DecidableEq J] (D : DFA α J) (s : J → J)
    (injective : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List α,D.evalFrom i w=j)
    (rank : (univ.image s).card+1=Fintype.card J) (x y : J) (ne : x≠y) (hit : s x=s y)
    (connected : ∀ U : Finset J,U.Nonempty → U≠univ →
      ∃ i∈U,∃ j∉U,∃ w : List α,({D.evalFrom i w,D.evalFrom j w}:Finset J)={x,y}) :
    ∀ i j : J,∃ w : List (Option α),(withGate D s).evalFrom i w=(withGate D s).evalFrom j w := by
  classical
  let M := withGate D s
  let bad (i j : J) := ¬∃ w : List (Option α),M.evalFrom i w=M.evalFrom j w
  let nb (i : J) := univ.filter (bad i)
  have mem (i j : J) : j∈nb i ↔ bad i j := by simp [nb]
  have irrefl (i : J) : ¬bad i i := fun h => h ⟨[],rfl⟩
  have symmetric (i j : J) (b : bad i j) : bad j i := by rintro ⟨w,e⟩;exact b ⟨w,e.symm⟩
  have persists (a : Option α) (i j : J) (b : bad i j) : bad (M.step i a) (M.step j a) := by
    rintro ⟨w,e⟩
    exact b ⟨a::w,e⟩
  have stable (i : J) (a : α) : (nb i).image (fun j => D.step j a)⊆nb (D.step i a) := by
    intro z hz;obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (mem _ _).mpr (persists (some a) _ _ ((mem _ _).mp hj))
  have regular := regularNeighbors D injective reach nb stable
  have transport (i : J) (a : α) : (nb i).image (fun j => D.step j a)=nb (D.step i a) :=
    eq_of_subset_of_card_le (stable i a) (by rw [card_image_of_injective _ (injective a),regular (D.step i a) i])
  have preTwin (i j : J) (w : List α) (eq : nb (D.evalFrom i w)=nb (D.evalFrom j w)) : nb i=nb j := by
    induction w generalizing i j with
    | nil => exact eq
    | cons a w ih =>
      have e := ih (D.step i a) (D.step j a) eq
      rw [←transport,←transport] at e
      exact (Finset.image_injective (injective a)) e
  let R := univ.erase x
  have same : R.image s=univ.image s := by
    apply le_antisymm (image_subset_iff.mpr (fun i _ => mem_image_of_mem s (mem_univ i)))
    intro z hz;obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    by_cases eq : u=x
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq ▸ hit.symm⟩
    · exact mem_image.mpr ⟨u,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩
  have rc : R.card+1=Fintype.card J := by simpa [R] using card_erase_add_one (mem_univ x)
  have one := injOn_of_card_image_eq (show (R.image s).card=R.card by rw [same];omega)
  have k : ¬bad x y := fun n => n ⟨[none],hit⟩
  have inR (i : J) (hx : i=x ∨ i=y) : nb i⊆R := by
    intro t ht
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro e
    have b := (mem _ _).mp ht
    rcases hx with rfl|rfl
    · exact irrefl _ (e ▸ b)
    · exact k (symmetric _ _ (e ▸ b))
  have gateImage (i : J) (hx : i=x ∨ i=y) : (nb i).image s=nb (s i) := by
    have subset : (nb i).image s⊆nb (s i) := by
      intro z hz;obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem _ _).mpr (persists none _ _ ((mem _ _).mp ht))
    apply eq_of_subset_of_card_le subset
    rw [card_image_of_injOn (fun _ h _ h' e => one (inR i hx h) (inR i hx h') e),regular (s i) i]
  have twins : nb x=nb y := by
    have eq : (nb x).image s=(nb y).image s := by rw [gateImage x (.inl rfl),gateImage y (.inr rfl),hit]
    ext t
    constructor
    · intro h
      obtain ⟨q,hq,hv⟩ := mem_image.mp (eq ▸ mem_image_of_mem s h)
      exact one (inR y (.inr rfl) hq) (inR x (.inl rfl) h) hv ▸ hq
    · intro h
      obtain ⟨q,hq,hv⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem s h)
      exact one (inR x (.inl rfl) hq) (inR y (.inr rfl) h) hv ▸ hq
  have kernelEdge (i j : J) (w : List α) (edge : ({D.evalFrom i w,D.evalFrom j w}:Finset J)={x,y}) : nb i=nb j := by
    apply preTwin i j w
    have p : D.evalFrom i w∈({x,y}:Finset J) := edge ▸ (show D.evalFrom i w∈({D.evalFrom i w,D.evalFrom j w}:Finset J) by simp)
    have q : D.evalFrom j w∈({x,y}:Finset J) := edge ▸ (show D.evalFrom j w∈({D.evalFrom i w,D.evalFrom j w}:Finset J) by simp)
    simp only [mem_insert,mem_singleton] at p q
    rcases p with a|a <;> rcases q with b|b <;> rw [a,b] <;> simp_all
  intro i j
  let U := univ.filter (fun z => nb z=nb i)
  have ui : i∈U := by simp [U]
  have all : U=univ := by
    by_contra proper
    obtain ⟨a,ha,b,hb,w,e⟩ := connected U ⟨i,ui⟩ proper
    exact hb (mem_filter.mpr ⟨mem_univ _,(kernelEdge a b w e).symm.trans (mem_filter.mp ha).2⟩)
  have univj : j∈U := all ▸ mem_univ _
  have eq := (mem_filter.mp univj).2
  by_contra no
  have h : j∈nb i := (mem _ _).mpr no
  exact irrefl j ((mem _ _).mp (eq ▸ h))

#print axioms merge
end DefectOneConnectivity
