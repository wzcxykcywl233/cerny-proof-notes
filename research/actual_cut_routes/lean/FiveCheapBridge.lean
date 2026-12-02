import FivePointReturns
import RankSixBalance

/-! A genuine rank-at-most-five word on a strongly connected table. Either a
short second singular return reaches four, or the transitive five-point
menu directly resets the table. All bounds are in the original alphabet. -/
namespace FiveCheapBridge
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- Five-point input for the two-orbit alternative. The discounted
permutation is an actual original word. -/
def Rule {α Q : Type*} (M : DFA α Q) : Prop :=
  ∀ (e : Fin 5 → Q) (A : Equiv.Perm (Fin 5) → Prop) (_ : FiveFamilyCover.Crosses A) (P C : ℕ) (_ : C≤P)
    (_ : ∀ g,A g → ∃ u : List α,u.length≤P ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (g : Equiv.Perm (Fin 5)) (_ : g≠1)
    (_ : ∃ u : List α,u.length≤C ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (h : List α) (s : Fin 5 → Fin 5) (_ : ∀ i,M.evalFrom (e i) h=e (s i)) (_ : ¬Function.Injective s),
    ∃ w : List α,∃ q : Q,(∀ i,M.evalFrom (e i) w=q) ∧ w.length≤11*P+C+4*h.length

/-- If all shallow rows were the identity, each physical fiber would already
contain a forward ball of size at least 1+j, contradicting the state count. -/
theorem nontrivial {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : Fin 5 → Q) (c : Q → Fin 5) (onto : Function.Surjective c)
    (j : ℕ) (room : Fintype.card Q<5+5*j) : ∃ (w : List α) (i : Fin 5),w.length≤j ∧ c (M.evalFrom (e i) w)≠i := by
  classical
  by_contra! fixed
  let B (i : Fin 5) := univ.filter (fun q : Q => c q=i)
  have grows (i : Fin 5) : 1+j≤(B i).card := by
    have proper : B i≠univ := by
      obtain ⟨t,ne⟩ := exists_ne i
      obtain ⟨q,z⟩ := onto t
      intro full
      have h : q∈B i := full ▸ mem_univ _
      exact ne (z ▸ (mem_filter.mp h).2)
    have g := short_ball M reach {e i} (B i) (singleton_nonempty _) proper j (by
      intro q hq w wl
      rw [mem_singleton.mp hq]
      exact mem_filter.mpr ⟨mem_univ _,fixed w i wl⟩)
    simpa using g
  have total : (∑ i : Fin 5,(B i).card)=Fintype.card Q := by
    simpa [B] using sum_card_fiberwise_eq_card_filter (univ : Finset Q) (univ : Finset (Fin 5)) c
  have h := sum_le_sum (s:=(univ : Finset (Fin 5))) (fun i _ => grows i)
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,total] at h
  omega

theorem splitPrefix {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (rule : Rule M) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) (k : ℕ)
    (room : Fintype.card Q<5+2*k) (j : ℕ) (jk : j≤k) (cheapRoom : Fintype.card Q<5+5*j) :
    (∃ u : List α,(univ.image (fun q => M.evalFrom q (v++u))).card≤4 ∧ (v++u).length≤2*v.length+k) ∨
    (∃ w : List α,M.IsSynchronizingWord (v++w) ∧ (v++w).length≤17*v.length+11*k+j+4*(Fintype.card Q-4)) := by
  classical
  by_cases low : (univ.image (fun q => M.evalFrom q v)).card≤4
  · exact Or.inl ⟨[],by simpa using low,by simp;omega⟩
  let S := univ.image (fun q => M.evalFrom q v)
  let J := Fin 5
  have rc : S.card=5 := by dsimp [S];omega
  let ix : S ≃ J := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rc)
  let e (i : J) : Q := (ix.symm i).val
  let c (q : Q) : J := ix ⟨M.evalFrom q v,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q v=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  let row (w : List α) (i : J) := c (M.evalFrom (e i) w)
  by_cases all : ∀ w : List α,w.length≤k → Function.Injective (row w)
  swap
  · push Not at all
    obtain ⟨w,wl,bad⟩ := all
    have small : (univ.image (row w)).card≤4 := by
      have le := (univ.image (row w)).card_le_univ
      by_contra! big
      have eq : (univ.image (row w)).card=(univ : Finset J).card := by simp [J] at le ⊢;omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q ((v++w)++v))⊆(univ.image (row w)).image e := by
      intro q hq;obtain ⟨z,_,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨row w (c z),mem_image_of_mem _ (mem_univ _),by
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,entry z,entry (M.evalFrom (e (c z)) w)]⟩
    exact Or.inl ⟨w++v,by simpa only [List.append_assoc] using (card_le_card sub).trans (card_image_le.trans small),by simp;omega⟩
  let A (g : Equiv.Perm J) := ∃ w : List α,w.length≤k ∧ ∀i,row w i=g i
  have raw (g : Equiv.Perm J) (hg : A g) : ∃ u : List α,u.length≤k+v.length ∧
      ∀ i,M.evalFrom (e i) u=e (g i) := by
    obtain ⟨w,wl,act⟩ := hg
    exact ⟨w++v,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];exact congrArg e (act i)⟩
  have cross : FiveFamilyCover.Crosses A := by
    intro f f1 f0
    by_contra! zero
    let X : Finset J := univ.filter (fun i => f i=true)
    have xn : X.Nonempty := by obtain ⟨i,hi⟩ := f1;exact ⟨i,by simp [X,hi]⟩
    have cn : Xᶜ.Nonempty := by obtain ⟨i,hi⟩ := f0;exact ⟨i,by simp [X,hi]⟩
    have keep (w : List α) (wl : w.length≤k) (i : J) : row w i∈X ↔ i∈X := by
      let g := Equiv.ofBijective (row w) (Finite.injective_iff_bijective.mp (all w wl))
      have hg : A g := ⟨w,wl,fun _ => rfl⟩
      have inc : X.image (row w)⊆X := by
        apply image_subset_iff.mpr
        intro j hj
        have h : f j=true := (mem_filter.mp hj).2
        have v := zero g hg j h
        exact mem_filter.mpr ⟨mem_univ _,by simpa [g] using v⟩
      have eq := eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ (all w wl)])
      constructor
      · intro hi;rw [←eq] at hi
        obtain ⟨j,hj,same⟩ := mem_image.mp hi
        exact (all w wl same) ▸ hj
      · exact fun hi => inc (mem_image_of_mem _ hi)
    let P := univ.filter (fun q : Q => c q∈X)
    have pn : P≠univ := by
      obtain ⟨i,hi⟩ := cn;obtain ⟨q,eq⟩ := onto i
      intro pu;have hp : q∈P := pu ▸ mem_univ _
      exact (mem_compl.mp hi) (eq ▸ (mem_filter.mp hp).2)
    have pc : Pᶜ≠univ := by
      obtain ⟨i,hi⟩ := xn;obtain ⟨q,eq⟩ := onto i
      intro pu;have hp : q∈Pᶜ := pu ▸ mem_univ _
      exact (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _,eq ▸ hi⟩)
    have g1 := short_ball M reach (X.image e) P (xn.image _) pn k (by
      intro q hq w wl;obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,(keep w wl i).mpr hi⟩)
    have g2 := short_ball M reach (Xᶜ.image e) Pᶜ (cn.image _) pc k (by
      intro q hq w wl;obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_compl.mpr (fun hp => (mem_compl.mp hi) ((keep w wl i).mp (mem_filter.mp hp).2)))
    rw [card_image_of_injective _ ei] at g1 g2
    rw [card_compl,card_compl] at g2
    have up := X.card_le_univ
    have op := P.card_le_univ
    simp [J] at up g2;omega
  obtain ⟨z,i,zl,ne⟩ := nontrivial M reach e c onto j cheapRoom
  let g := Equiv.ofBijective (row z) (Finite.injective_iff_bijective.mp (all z (zl.trans jk)))
  have changed : g≠1 := by
    intro eq
    exact ne (congrArg (fun f : Equiv.Perm J => f i) eq)
  have cheap : ∃ u : List α,u.length≤j+v.length ∧ ∀ i,M.evalFrom (e i) u=e (g i) :=
    ⟨z++v,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];rfl⟩
  obtain ⟨w,wl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have act (i : J) : M.evalFrom (e i) (w++v)=e (row w i) := by rw [DFA.evalFrom_of_append,entry]
  obtain ⟨z,q,hz,zl⟩ := rule e A cross (k+v.length) (j+v.length) (by omega) raw g changed cheap (w++v) (row w) act bad
  refine Or.inr ⟨z,⟨q,fun x => by rw [DFA.evalFrom_of_append,entry,hz]⟩,?_⟩
  have up := Fintype.card_le_of_surjective c onto
  simp [J] at up wl
  simp at zl ⊢;omega

theorem split {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (rule : Rule M) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) (k : ℕ)
    (room : Fintype.card Q<5+2*k) (j : ℕ) (jk : j≤k) (cheapRoom : Fintype.card Q<5+5*j) :
    (∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card≤4 ∧ u.length≤2*v.length+k) ∨
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤17*v.length+11*k+j+4*(Fintype.card Q-4)) := by
  rcases splitPrefix M rule hs reach v rank k room j jk cheapRoom with ⟨u,hr,hl⟩|⟨u,hw,hl⟩
  · exact Or.inl ⟨v++u,hr,hl⟩
  · exact Or.inr ⟨v++u,hw,hl⟩

#print axioms nontrivial
#print axioms split
end FiveCheapBridge
