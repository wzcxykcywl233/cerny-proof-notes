import ColorBall
import TripleMergeTools

/-! Use the colors of the cheap kernel-edge graph in the original table.
Two representatives of the same color already have their positive route.
Otherwise all three colors occur in the actual triple and Pin is applicable. -/
namespace ColorPhysical
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem shorten {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (A : Set Perm) (p : A → ℕ) (B : ℕ)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : I) (xy : x≠y) (hit : s x=s y)
    (color : I → Fin 3) (ontoColor : Function.Surjective color)
    (tight : ∀ i j,color i=color j → i=j ∨ ColorBall.CheapPair A p B {x,y} i j)
    (T : Edge) (small : T.card≤3) :
    ∃ u : List α,u.length≤(Fintype.card Q-1)+B+h.length ∧ (T.image (fun i => M.evalFrom (e i) u)).card≤2 := by
  classical
  have finish (V : Edge) (sz : V.card≤3) (i j : I) (ii : i∈V) (jj : j∈V)
      (g : ColorBall.CheapPair A p B {x,y} i j) :
      ∃ u : List α,u.length≤B+h.length ∧ (V.image (fun q => M.evalFrom (e q) u)).card≤2 := by
    obtain ⟨_,w,wl,eq⟩ := g
    obtain ⟨u,ul,ac⟩ := raw w
    have into : pre A {x,y} w⊆V := by rw [eq];simp [insert_subset_iff,ii,jj]
    exact ⟨u++h,by simp;omega,on_edge M e A x y xy h s gate hit V sz w u ac into⟩
  by_cases low : T.card≤2
  · exact ⟨[],by simp,card_image_le.trans low⟩
  have tr : T.card=3 := by omega
  let label (z : T) := color z.val
  by_cases inj : Function.Injective label
  swap
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,eq,ne⟩ := inj
    have diff : i.val≠j.val := fun h => ne (Subtype.ext h)
    obtain ⟨u,ul,last⟩ := finish T small i.val j.val i.property j.property ((tight _ _ eq).resolve_left diff)
    exact ⟨u,by omega,last⟩
  let cc := color ∘ c
  have os : Function.Surjective cc := ontoColor.comp onto
  have sz : Fintype.card T=Fintype.card (Fin 3) := by rw [Fintype.card_coe,Fintype.card_fin,tr]
  let labels : T ≃ Fin 3 := Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,sz⟩)
  let rep (z : Fin 3) : Q := e (labels.symm z).val
  have three : Fintype.card (Fin 3)=3 := Fintype.card_fin _
  have enough : 3≤Fintype.card Q := three ▸ Fintype.card_le_of_surjective cc os
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs cc os rep (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩ := bad
  let row (k : I) := c (M.evalFrom (e k) v)
  let W := T.image row
  let i' := labels.symm i
  let j' := labels.symm j
  have ne : i'.val≠j'.val := fun eq => diff (labels.symm.injective (Subtype.ext eq))
  have act (k : I) : M.evalFrom (e k) (v++[a])=e (row k) := by simpa [row,DFA.evalFrom_of_append] using entry (M.evalFrom (e k) v)
  have land : Lands M e T (v++[a]) W := fun k hk => ⟨row k,mem_image_of_mem _ hk,act k⟩
  have tw : W.card≤3 := card_image_le.trans small
  rcases tight (row i'.val) (row j'.val) same with eq|edge
  · have two := loses row T small i'.val j'.val i'.property j'.property ne eq
    have t := glue M e T W (v++[a]) [] land (card_image_le.trans two)
    exact ⟨v++[a],by simp;omega,by simpa using t⟩
  · obtain ⟨u,ul,two⟩ := finish W tw _ _ (mem_image_of_mem _ i'.property) (mem_image_of_mem _ j'.property) edge
    exact ⟨(v++[a])++u,by simp;omega,glue M e T W _ _ land two⟩

#print axioms shorten
end ColorPhysical
