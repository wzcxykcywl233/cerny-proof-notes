import SaturatedRows

/-! Short-return invariance forces one extra physical state in the
corresponding fibre pool at every positive level before an eventual
exit. Only one actual eventual exit is required. -/
namespace DepthPools
open Finset SaturatedRows
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

noncomputable def pool (c : Q → I) (X : Finset I) := univ.filter (fun q => c q∈X)
noncomputable def ball (M : DFA A Q) (B : Finset Q) (j : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun x => ∃ q∈B,∃ u : List A,u.length≤j ∧ M.evalFrom q u=x)

theorem inside (M : DFA A Q) (B : Finset Q) (j : ℕ) (x : Q) :
    x∈ball M B j ↔ ∃ q∈B,∃ u : List A,u.length≤j ∧ M.evalFrom q u=x := by
  classical
  simp [ball]
theorem mono (M : DFA A Q) (B : Finset Q) {j k : ℕ} (le : j≤k) : ball M B j⊆ball M B k := by
  intro x mem;obtain ⟨q,h,u,ul,hit⟩:=(inside _ _ _ _).mp mem;exact (inside _ _ _ _).mpr ⟨q,h,u,ul.trans le,hit⟩

theorem growing (M : DFA A Q) (B P : Finset Q) (d : ℕ)
    (stays : ∀ q∈B,∀ u : List A,u.length≤d → M.evalFrom q u∈P)
    (escapes : ∃ q∈B,∃ u : List A,M.evalFrom q u∉P) : B.card+d≤P.card := by
  classical
  have subset (j : ℕ) (le : j≤d) : ball M B j⊆P := by
    rintro x h;obtain ⟨q,qB,u,ul,rfl⟩:=(inside _ _ _ _).mp h;exact stays q qB u (ul.trans le)
  have starts (j : ℕ) : B⊆ball M B j := by
    intro q mem;exact (inside _ _ _ _).mpr ⟨q,mem,[],by simp,rfl⟩
  have strict (j : ℕ) (le : j<d) : ball M B j⊂ball M B (j+1) := by
    refine lt_iff_le_not_ge.mpr ⟨mono M B (Nat.le_succ j),?_⟩
    intro back
    have closed (x : Q) (hx : x∈ball M B j) (a : A) : M.step x a∈ball M B j := by
      apply back;obtain ⟨q,qB,u,ul,rfl⟩:=(inside _ _ _ _).mp hx
      exact (inside _ _ _ _).mpr ⟨q,qB,u++[a],by simp;omega,by simp [DFA.evalFrom_of_append]⟩
    have all (u : List A) : ∀ x∈ball M B j,M.evalFrom x u∈ball M B j := by
      induction u with
      | nil => exact fun _ h => h
      | cons a u ih => exact fun x hx => ih _ (closed x hx a)
    obtain ⟨q,qB,u,exit⟩:=escapes;exact exit (subset j le.le (all u q (starts j qB)))
  have count (j : ℕ) (le : j≤d) : B.card+j≤(ball M B j).card := by
    induction j with
    | zero => simpa using card_le_card (starts 0)
    | succ j ih => have a:=ih (by omega);have b:=card_lt_card (strict j (by omega));omega
  exact (count d le_rfl).trans (card_le_card (subset d le_rfl))

theorem cost (M : DFA A Q) (e : I → Q) (c : Q → I) (ein : Function.Injective e)
    (X : Finset I) (d : ℕ) (stable : ∀ i∈X,∀ w : List A,w.length≤d → ret M e c w i∈X)
    (leave : ∃ i∈X,∃ w : List A,ret M e c w i∉X) :
    X.card+d≤(pool c X).card := by
  classical
  have bound:=growing M (X.image e) (pool c X) d (by
    intro q h u ul;obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,stable i hi u ul⟩) (by
    obtain ⟨i,hi,u,hu⟩:=leave
    exact ⟨e i,mem_image_of_mem _ hi,u,fun mem => hu (mem_filter.mp mem).2⟩)
  rwa [card_image_of_injective _ ein] at bound

theorem complement (c : Q → I) (X : Finset I) : (pool c Xᶜ).card+(pool c X).card=Fintype.card Q := by
  classical
  have eq : pool c Xᶜ=(pool c X)ᶜ := by ext q;simp [pool]
  rw [eq,card_compl,←card_univ (α:=Q)];exact Nat.sub_add_cancel (card_le_univ _)

theorem split (M : DFA A Q) (e : I → Q) (c : Q → I) (ein : Function.Injective e)
    (X : Finset I) (d : ℕ) (stable : ∀ w : List A,w.length≤d → ∀ i,ret M e c w i∈X ↔ i∈X)
    (leave : ∃ i∈X,∃ w : List A,ret M e c w i∉X)
    (enter : ∃ i∉X,∃ w : List A,ret M e c w i∈X) :
    Fintype.card I+2*d≤Fintype.card Q := by
  classical
  have first:=cost M e c ein X d (fun i hi w wl => (stable w wl i).mpr hi) leave
  have second:=cost M e c ein Xᶜ d (by
    intro i hi w wl;exact mem_compl.mpr (fun h => (mem_compl.mp hi) ((stable w wl i).mp h))) (by
    obtain ⟨i,hi,u,h⟩:=enter
    exact ⟨i,mem_compl.mpr hi,u,fun mem => mem_compl.mp mem h⟩)
  have size:=complement c X
  have ic:=card_le_univ X
  rw [card_compl] at second;omega

#print axioms cost
#print axioms split
end DepthPools
