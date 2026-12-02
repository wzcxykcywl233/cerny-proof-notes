import FiveProgramRealizeRows

/-! Transfer a checked menu through a relabelling of the physical outputs. -/
namespace FivePriceFamily
open FiveFamilyCover
theorem reset (tables : ∀ g∈WeightedFiveCheck.listed,FiveProgramTableTools.Tables g)
    {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (A : Equiv.Perm (Fin 5) → Prop) (cross : FiveFamilyCover.Crosses A) (price C den scale : Nat)
    (available : ∀ a,A a → ∃ x : List α,x.length≤price ∧ ∀ i,M.evalFrom (e i) x=e (a i))
    (cheapPerm : Equiv.Perm (Fin 5)) (nonid : cheapPerm≠1)
    (cheap : ∃ x : List α,x.length≤C ∧ ∀ i,M.evalFrom (e i) x=e (cheapPerm i))
    (z : List α) (s : Fin 5 → Fin 5) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s)
    (hp : den*price≤14*scale) (hc : den*C≤11*scale) (hf : den*z.length≤20*scale) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ den*v.length≤217*scale := by
  obtain ⟨k,hk,ρ,hρ⟩ := find_listed A cross
  let s' (i : Fin 5) := ρ.symm (s (ρ i))
  have hs' : ¬Function.Injective s' := by
    intro inj
    apply hs
    intro x y h
    have eq : s' (ρ.symm x)=s' (ρ.symm y) := by simp [s',h]
    exact ρ.symm.injective (inj eq)
  let c' := ρ.trans (cheapPerm.trans ρ.symm)
  have ne : c'≠1 := by
    intro eq
    apply nonid
    apply Equiv.ext
    intro i
    have h := DFunLike.congr_fun eq (ρ.symm i)
    simpa [c'] using congrArg ρ h
  obtain ⟨x,xl,xact⟩ := cheap
  obtain ⟨v,q,act,vl⟩ := FiveProgramRealizeRows.reset M (e ∘ ρ) _ (tables _ (terminal_rows k hk))
    price C den scale (by
      intro p mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,ha,acts⟩ := hρ i hi
      obtain ⟨u,ul,op⟩ := available a ha
      let σ := ρ.trans (a.trans ρ.symm)
      have equals (j : Fin 5) : FiveFamilyCover.act i j=σ j := by simp [σ,acts]
      exact ⟨σ,u,fun j => by fin_cases j <;> simp [row,equals],fun j => by simp [σ,op],ul,by simp [row]⟩)
    c' ne ⟨x,xl,fun i => by simp [c',xact]⟩ z s' (fun i => by simp [s',hz]) hs' hp hc hf
  exact ⟨v,q,fun j => by simpa using act (ρ.symm j),vl⟩
#print axioms reset
end FivePriceFamily
