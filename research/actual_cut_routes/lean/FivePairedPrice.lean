import FiveDiscountedAssembly
import FiveHoleDiscount

namespace FivePairedPrice
open FiveFamilyCover
theorem reset {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (A : Equiv.Perm (Fin 5) → Prop) (cross : FiveFamilyCover.Crosses A) (price C : Nat)
    (le : C≤price)
    (available : ∀ a,A a → ∃ x : List α,x.length≤price ∧ ∀ i, M.evalFrom (e i) x=e (a i))
    (cheapPerm : Equiv.Perm (Fin 5)) (nonid : cheapPerm≠1)
    (cheap : ∃ x : List α,x.length≤C ∧ ∀ i, M.evalFrom (e i) x=e (cheapPerm i))
    (z : List α) (s : Fin 5 → Fin 5) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s) :
    ∃ w : List α, ∃ q : Q,(∀ i,M.evalFrom (e i) w=q) ∧ w.length≤11*price+C+4*z.length := by
  obtain ⟨k,hk,ρ,hρ⟩ := find_listed A cross
  let s' (i : Fin 5) := ρ.symm (s (ρ i))
  have hs' : ¬ Function.Injective s' := by
    intro inj
    apply hs
    intro x y h
    have eq : s' (ρ.symm x) = s' (ρ.symm y) := by simp [s',h]
    exact ρ.symm.injective (inj eq)
  have hop (x y : Fin 5) : ∃ (u : List α) (π : Equiv.Perm (Fin 5)),u.length≤3*price+C ∧ π x=y ∧
      ∀ i,M.evalFrom ((e ∘ ρ) i) u=(e ∘ ρ) (π i) := by
    obtain ⟨u,π,ul,arr,hm⟩ := FiveHoleDiscount.hole M e A cross price C le available cheapPerm nonid cheap (ρ x) (ρ y)
    exact ⟨u,ρ.trans (π.trans ρ.symm),ul,by simpa using congrArg ρ.symm arr,fun i => by simp [hm]⟩
  obtain ⟨v,q,hv,hl⟩ := FiveDiscountedAssembly.assemble M (e ∘ ρ) z s'
    (fun i => by simp [s',hz]) hs' price C hop _ (terminal_rows k hk) (by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨a,ha,acts⟩ := hρ i hi
      obtain ⟨x,hx,hraw⟩ := available a ha
      let σ := ρ.trans (a.trans ρ.symm)
      have equals (j : Fin 5) : act i j = σ j := by simp [σ,acts]
      exact ⟨σ,x,fun j => by fin_cases j <;> simp [row,equals],fun j => by simp [σ,hraw],hx,by simp [row]⟩)
  exact ⟨v,q,fun j => by simpa using hv (ρ.symm j),hl⟩

#print axioms reset
end FivePairedPrice
