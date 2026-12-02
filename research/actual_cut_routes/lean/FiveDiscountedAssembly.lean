import FiveMiddleExpansion

namespace FiveDiscountedAssembly
open Finset
theorem assemble {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (h : List α) (s : Fin 5 → Fin 5) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (bad : ¬Function.Injective s) (P C : Nat)
    (hop : ∀ x y : Fin 5, ∃ (u : List α) (π : Equiv.Perm (Fin 5)), u.length≤3*P+C ∧
      π x=y ∧ ∀ i,M.evalFrom (e i) u=e (π i))
    (g : List (List Nat)) (hg : g∈WeightedFiveCheck.listed)
    (raw : ∀ p∈g, ∃ (σ : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5, p[i.val]! = (σ i).val) ∧
      (∀ i, M.evalFrom (e i) x = e (σ i)) ∧ x.length≤P ∧ p.length=5) :
    ∃ w : List α, ∃ q : Q,(∀ i,M.evalFrom (e i) w=q) ∧ w.length≤11*P+C+4*h.length := by
  classical
  obtain ⟨d,ds,nav⟩ := FiveMiddleExpansion.obtain_budgets M e s bad g hg P raw
  let cost (k : Nat) := h.length + if k=4 then 3*P+C else d k*P
  obtain ⟨w,q,hw,wl⟩ := WeightedFive.rank_potential M e h s gate bad cost (by
    intro T lo hi
    by_cases four : T.card=4
    · have missing : ¬Function.Surjective s := fun full => bad (Finite.injective_iff_surjective.mpr full)
      unfold Function.Surjective at missing
      push Not at missing
      obtain ⟨x,hx⟩ := missing
      have csize : Tᶜ.card=1 := by rw [card_compl,four];decide
      obtain ⟨y,hy⟩ := card_eq_one.mp csize
      obtain ⟨v,π,vl,arr,move⟩ := hop x y
      refine ⟨h++v,univ,by simp [cost,four];omega,by simp [four],?_⟩
      intro i _
      have ok : π (s i)∈T := by
        by_contra fail
        have mem : π (s i)∈Tᶜ := mem_compl.mpr fail
        rw [hy,mem_singleton] at mem
        exact hx i (π.injective (mem.trans arr.symm))
      exact ⟨π (s i),ok,by simp [DFA.evalFrom_of_append,gate,move]⟩
    · obtain ⟨v,σ,vl,move,ex⟩ := nav T (by omega)
      refine ⟨h++v,univ.filter (fun i => σ (s i)∈T),by simp [cost,four];omega,ex,?_⟩
      intro i hi'
      exact ⟨σ (s i),(mem_filter.mp hi').2,by simp [DFA.evalFrom_of_append,gate,move]⟩)
  refine ⟨w,q,hw,?_⟩
  have pay := Nat.mul_le_mul_right P ds
  simp only [Nat.add_mul] at pay
  simp [cost] at wl
  omega
#print axioms assemble
end FiveDiscountedAssembly
