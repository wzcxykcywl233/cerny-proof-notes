import TwoPoolPartition

/-! Locate a crossing row and rule out two simultaneous first exits when
only enough physical states for two single-depth pools are available. -/
namespace PhysicalCut
open Finset PoolRows TwoPoolPartition
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem castRow {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I)
    (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q)) (w : List α) (k : ℕ) (wl : w.length≤k) :
    Row M e (row M e c w) (k+t.length) := by
  exact ⟨w++t,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry];rfl⟩

theorem outside {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I)
    (on : O.Nonempty) (op : O≠univ) : ∃ w : List α,w.length≤Fintype.card Q-O.card ∧
      ∃ i∈O,row M e c w i∉O := by
  classical
  by_contra! all
  obtain ⟨i,noti⟩ : ∃ i,i∉O := by by_contra! every;exact op (eq_univ_of_forall every)
  obtain ⟨q,eq⟩ := onto i
  have prop : pool c O≠univ := fun h => noti (eq ▸ (mem_filter.mp (show q∈pool c O from h ▸ mem_univ _)).2)
  have h := short_ball M reach (O.image e) (pool c O) (on.image _) prop (Fintype.card Q-O.card) (by
    intro x hx w wl;obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,all w wl j hj⟩)
  rw [card_image_of_injective _ ei] at h
  have sm := card_lt_card (ssubset_of_subset_of_ne (subset_univ _) prop)
  rw [card_univ] at sm;omega

theorem cross {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I)
    (on : O.Nonempty) (cn : Oᶜ.Nonempty) (j : ℕ) (cap : Fintype.card Q<Fintype.card I+2*j) :
    ∃ w : List α,w.length≤j ∧ ¬∀ i,row M e c w i∈O ↔ i∈O := by
  classical
  by_contra! all
  have op : O≠univ := by obtain ⟨x,h⟩ := cn;intro eq;exact (mem_compl.mp h) (eq ▸ mem_univ _)
  have cp : Oᶜ≠univ := by obtain ⟨x,h⟩ := on;intro eq;exact (mem_compl.mp (show x∈Oᶜ from eq ▸ mem_univ _)) h
  have keep : Invar M e c j O := all
  have vert := grow M reach e c ei onto O on op j keep
  have comp := grow M reach e c ei onto Oᶜ cn cp j (by intro w wl x;simp [keep w wl x])
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext i;simp [pool]
  rw [eq,card_compl,card_compl] at comp
  have co := O.card_le_univ;have cq := (pool c O).card_le_univ
  omega

theorem retains {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (O : Finset I) (cn : Oᶜ.Nonempty)
    (k : ℕ) (keep : Invar M e c k O) (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w))
    (cap : Fintype.card Q<Fintype.card I+3*k) (two : O.card=2) (w : List α) (wl : w.length≤k+1) :
    ∃ i∈O,row M e c w i∈O := by
  classical
  have on : O.Nonempty := card_pos.mp (by omega)
  by_cases early : w.length≤k
  · obtain ⟨i,hi⟩ := on;exact ⟨i,hi,(keep w early i).mpr hi⟩
  by_contra! leaves
  have high := CrossLayerWitness.pay M e c ei O O (by rfl) k (fun u ul i hi => (keep u ul i).mpr hi)
    faith w (by omega) leaves
  change O.card+k*O.card≤(pool c O).card at high
  rw [two] at high
  have cp : Oᶜ≠univ := by obtain ⟨x,h⟩ := on;intro eq;exact (mem_compl.mp (show x∈Oᶜ from eq ▸ mem_univ _)) h
  have comp := grow M reach e c ei onto Oᶜ cn cp k (by intro v vl x;simp [keep v vl x])
  have eq : pool c Oᶜ=(pool c O)ᶜ := by ext i;simp [pool]
  rw [eq,card_compl,card_compl,two] at comp
  have co := O.card_le_univ;have cq := (pool c O).card_le_univ
  omega

#print axioms retains
end PhysicalCut
