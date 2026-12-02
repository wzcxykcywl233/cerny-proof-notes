import FiveCheapBridge
import FiveExactPrice

namespace FiveScaled
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem splitPrefix {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (v : List α)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) (k : ℕ)
    (room : Fintype.card Q<5+2*k) (j : ℕ) (jk : j≤k) (cheapRoom : Fintype.card Q<5+5*j)
    (den scale : ℕ) (pu : den*(k+v.length)≤14*scale) (cu : den*(j+v.length)≤11*scale)
    (fu : den*(Fintype.card Q-4+v.length)≤20*scale) :
    (∃ u : List α,(univ.image (fun q => M.evalFrom q (v++u))).card≤4 ∧ (v++u).length≤2*v.length+k) ∨
    (∃ w : List α,M.IsSynchronizingWord (v++w) ∧ den*w.length≤217*scale) := by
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
  obtain ⟨z,i,zl,ne⟩ := FiveCheapBridge.nontrivial M reach e c onto j cheapRoom
  let g := Equiv.ofBijective (row z) (Finite.injective_iff_bijective.mp (all z (zl.trans jk)))
  have changed : g≠1 := by
    intro eq
    exact ne (congrArg (fun f : Equiv.Perm J => f i) eq)
  have cheap : ∃ u : List α,u.length≤j+v.length ∧ ∀ i,M.evalFrom (e i) u=e (g i) :=
    ⟨z++v,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];rfl⟩
  obtain ⟨w,wl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have act (i : J) : M.evalFrom (e i) (w++v)=e (row w i) := by rw [DFA.evalFrom_of_append,entry]
  have up := Fintype.card_le_of_surjective c onto
  simp [J] at up wl
  have bound : (w++v).length≤Fintype.card Q-4+v.length := by simp;omega
  obtain ⟨z,q,hz,zl⟩ := FiveExactPrice.reset M e A cross (k+v.length) (j+v.length) den scale raw g changed cheap (w++v) (row w) act bad pu cu ((Nat.mul_le_mul_left _ bound).trans fu)
  exact Or.inr ⟨z,⟨q,fun x => by rw [DFA.evalFrom_of_append,entry,hz]⟩,zl⟩

#print axioms splitPrefix
end FiveScaled
