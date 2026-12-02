import FiveNormalRows
import FiveProgramLabels

/-! Lift the two kinds of five-point certificates to physical input words. -/
namespace FiveProgramRealizeRows
open FiveProgram WeightedFiveCheck

theorem reset {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (g : List (List Nat)) (tabs : FiveProgramTableTools.Tables g) (price C den scale : Nat)
    (raw : ∀ p∈g, ∃ (π : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5,p[i.val]! = (π i).val) ∧ (∀ i,M.evalFrom (e i) x=e (π i)) ∧ x.length≤price ∧ p.length=5)
    (cheapPerm : Equiv.Perm (Fin 5)) (ne : cheapPerm≠1)
    (cheap : ∃ x : List α,x.length≤C ∧ ∀ i,M.evalFrom (e i) x=e (cheapPerm i))
    (z : List α) (s : Fin 5 → Fin 5) (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬ Function.Injective s)
    (hp : den*price≤14*scale) (hc : den*C≤11*scale) (hf : den*z.length≤20*scale) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ den*v.length≤217*scale := by
  obtain ⟨wi,wi_lt,hdeg⟩ := degree_index s hs
  let idx : Fin 125 := ⟨wi,wi_lt⟩
  obtain ⟨ls,rare,llen,chain,mask,specials⟩ := tabs
  rcases FiveProgramTableTools.choose _ _ idx mask with rarecase|normalcase
  · obtain ⟨p,hp'⟩ := FiveProgramLabels.describe s idx hdeg
    obtain ⟨c,ce⟩ := FiveFamilyCover.all_perms cheapPerm cheapPerm.injective
    have cp : 0<c.val := by
      by_contra nc
      have zero : c=0 := Fin.ext (by omega)
      subst c
      have id : ∀ i : Fin 5,FiveFamilyCover.act 0 i=i := by decide
      apply ne
      apply Equiv.ext
      intro i
      exact (congrFun ce i).symm.trans (id i)
    obtain ⟨b,vb⟩ := specials _ rarecase p c cp
    apply FiveProgram.realizes M e g (gate wi p.val) (cheapRow c.val) den scale b vb
    intro a lo hi
    by_cases one : a=1
    · subst a
      exact ⟨z,hf,fun i => by simpa [FiveProgram.row] using (hz i).trans (congrArg e (hp' i))⟩
    by_cases two : a=2
    · subst a
      obtain ⟨x,xl,doit⟩ := cheap
      refine ⟨x,(Nat.mul_le_mul_left den xl).trans hc,fun i => ?_⟩
      simpa [FiveProgram.row,FiveProgramLabels.cheap_at,ce] using doit i
    · have inside : a-3<g.length := by omega
      let v := g[a-3]!
      have vin : v∈g := by dsimp only [v]; rw [getElem!_pos g (a-3) inside]; exact List.getElem_mem _
      obtain ⟨π,x,eq,acts,xl,_⟩ := raw v vin
      refine ⟨x,by simpa [FiveProgram.price,one,two] using (Nat.mul_le_mul_left den xl).trans hp,fun i => ?_⟩
      have out : readRow v i=π i := by
        apply Fin.ext
        change v[i.val]!%5=(π i).val
        rw [eq i,Nat.mod_eq_of_lt (π i).isLt]
      simpa only [FiveProgram.row,if_neg one,if_neg two] using (acts i).trans (congrArg e out.symm)
  · obtain ⟨v,q,act,vl⟩ := FiveNormalRows.normal M e z s hz hs g price raw ls llen chain idx hdeg normalcase
    refine ⟨v,q,act,?_⟩
    have sum := (Nat.mul_le_mul_left den vl)
    nlinarith only [sum,hp,hf,Nat.zero_le scale]

#print axioms reset
end FiveProgramRealizeRows
