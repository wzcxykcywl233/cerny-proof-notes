import ForwardSurvivorBudget

/-! Select two physical survivors, park one, and route the other using the
observed parking label. A final actual word returns all physical states. -/
namespace ParkingLabelRoute
open Finset ForwardSurvivorBudget
variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

theorem compress (D K : Finset Q) (b : List α) (ret : ∀ x,M.evalFrom x b∈D)
    (F J : ℕ)
    (split : ∀ x ∈ D,∀ y ∈ D,x≠y → ∃ w : List α,w.length≤F ∧
      ((M.evalFrom x w∈K ∧ M.evalFrom y w∈D) ∨ (M.evalFrom y w∈K ∧ M.evalFrom x w∈D)))
    (join : ∀ z∈K,∀ a∈D, ∃ h : List α,h.length≤J ∧ M.evalFrom z (h++b)=M.evalFrom a (h++b))
    (S : Finset Q) (sub : S ⊆ D) (big : 1<S.card) :
    ∃ w : List α, w.length≤F+J+b.length ∧ img M S w ⊆ D ∧ (img M S w).card<S.card := by
  classical
  obtain ⟨x,xS,y,yS,ne⟩ := one_lt_card.mp big
  obtain ⟨v,vl,cases⟩ := split x (sub xS) y (sub yS) ne
  have joined : ∃ h : List α, h.length≤J ∧
      M.evalFrom (M.evalFrom x v) (h++b)=M.evalFrom (M.evalFrom y v) (h++b) := by
    rcases cases with ⟨pk,ext⟩|⟨pk,ext⟩
    · exact join _ pk _ ext
    · obtain ⟨h,hl,eq⟩ := join _ pk _ ext
      exact ⟨h,hl,eq.symm⟩
  obtain ⟨h,hl,eq⟩ := joined
  let w := (v++h)++b
  have fin : img M S w ⊆ D := by
    intro q hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hq
    rw [show w=(v++h)++b from rfl,DFA.evalFrom_of_append]
    exact ret _
  have same : M.evalFrom x w=M.evalFrom y w := by
    simpa only [w,DFA.evalFrom_of_append] using eq
  exact ⟨w,by simp only [w,List.length_append];omega,fin,lower_if_collision M S w xS yS ne same⟩

theorem from_survivors (D K : Finset Q) (b : List α) (ret : ∀ x,M.evalFrom x b∈D)
    (F J : ℕ)
    (split : ∀ x ∈ D,∀ y ∈ D,x≠y → ∃ w : List α,w.length≤F ∧
      ((M.evalFrom x w∈K ∧ M.evalFrom y w∈D) ∨ (M.evalFrom y w∈K ∧ M.evalFrom x w∈D)))
    (join : ∀ z∈K,∀ a∈D, ∃ h : List α,h.length≤J ∧ M.evalFrom z (h++b)=M.evalFrom a (h++b))
    (u : List α) (S : Finset Q) (sub : S ⊆ D) (entry : ∀ x,M.evalFrom x u∈S) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤u.length+(S.card-1)*(F+J+b.length) := by
  classical
  have ne : S.Nonempty := ⟨_,entry M.start⟩
  have pos := card_pos.mpr ne
  obtain ⟨v,q,vl,hit⟩ := iterate M D _ (compress M D K b ret F J split join)
    (S.card-1) S sub ne (by omega)
  refine ⟨u++v,⟨q,fun x => ?_⟩,by simpa only [List.length_append] using Nat.add_le_add_left vl u.length⟩
  rw [DFA.evalFrom_of_append]
  exact hit _ (entry x)

theorem label_join (D K : Finset Q) (b : List α) (J : ℕ)
    (covered : ∀ z∈K,∃ x∈D,M.evalFrom x b=M.evalFrom z b)
    (route : ∀ a∈D,∀ x∈D,∃ h : List α,h.length≤J ∧ M.evalFrom a h=x ∧
      ∀ z∈K,M.evalFrom z (h++b)=M.evalFrom z b) :
    ∀ z∈K,∀ a∈D, ∃ h : List α,h.length≤J ∧ M.evalFrom z (h++b)=M.evalFrom a (h++b) := by
  intro z zk a ad
  obtain ⟨x,xd,same⟩ := covered z zk
  obtain ⟨h,hl,ax,keep⟩ := route a ad x xd
  refine ⟨h,hl,?_⟩
  rw [keep z zk,DFA.evalFrom_of_append,ax,same]

#print axioms from_survivors
#print axioms label_join
end ParkingLabelRoute
