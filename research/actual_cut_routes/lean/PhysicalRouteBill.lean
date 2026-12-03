import DyadicRouteBill
import BlockStageCost

/-! The two budgets can be applied to the length of a single literal list
of raw words. Event cardinalities are the distinct attained target sizes. -/
namespace PhysicalRouteBill
open Finset DyadicRouteBill

theorem raw {A : Type*} (L K T r n : ℕ) (words : Fin n → List A) (s : Fin n → ℕ)
    (distinct : Function.Injective s) (bounds : ∀j,1 ≤ s j ∧ s j≤r)
    (cost size : ℕ → ℕ) (normal : ∀i∈range L,cost i*2^i≤K)
    (thick : ∀i∈range L,2^i ≤ size i)
    (priced : ∀j,(words j).length ≤ ∑ i∈range L,(cost i + if size i∣s j then T else 0)) :
    (List.ofFn words).flatten.length ≤ 2*r*K+2*r*T := by
  classical
  let X:=(univ : Finset (Fin n)).image s
  have limits : X ⊆ Icc 1 r:=by
    rintro a ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp ha
    exact mem_Icc.mpr (bounds j)
  have xc : X.card=n:=by simp [X,card_image_of_injective _ distinct]
  have nc (i : ℕ) : (univ.filter fun j => size i∣s j).card=(X.filter fun a => size i∣a).card:=by
    have eq : (univ.filter fun j => size i∣s j).image s=(X.filter fun a => size i∣a) := by
      ext a
      simp [X];grind
    rw [←eq,card_image_of_injective _ distinct]
  have one (i : ℕ) :
      (∑ j : Fin n, (cost i + if size i∣s j then T else 0))=
      X.card*cost i+(X.filter fun a => size i∣a).card*T := by
    rw [sum_add_distrib,←sum_filter]
    simp [nc,xc]
  have bill:=Finset.sum_le_sum (s:=univ) (fun j _ => priced j)
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => one i)] at bill
  have costBound:=DyadicRouteBill.total L K T r X limits cost size normal thick
  simpa [List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def] using bill.trans costBound

theorem uniform {A : Type*} (L e r n : ℕ) (entry : List A) (words : Fin n → List A) (s : Fin n → ℕ)
    (distinct : Function.Injective s) (bounds : ∀j,1 ≤ s j ∧ s j≤r)
    (parts menu price width : ℕ → ℕ)
    (nonempty : ∀i∈range L,0<parts i) (space : ∀i∈range L,2^i*parts i≤r)
    (bounded : ∀i∈range L,menu i ≤ e/(2*2^i)+1)
    (allowed : ∀i∈range L,price i ≤ (parts i-1)*(entry.length+1)+e/2^i)
    (thick : ∀i∈range L,2^i ≤ width i)
    (priced : ∀j,(words j).length ≤ ∑ i∈range L,
      (2*(menu i+entry.length)+2*price i+(parts i-1)*(entry.length+1)+
      if width i∣s j then e+1+entry.length else 0)) :
    (entry++(List.ofFn words).flatten).length ≤
      entry.length+2*r*(3*e+3*r*(entry.length+1))+2*r*(e+1+entry.length) := by
  let normal (i : ℕ):=2*(menu i+entry.length)+2*price i+(parts i-1)*(entry.length+1)
  have proof (i : ℕ) (hi : i∈range L) : normal i*2^i ≤3*e+3*r*(entry.length+1) :=
    BlockStageCost.capped _ _ _ _ _ _ _ (nonempty i hi) (space i hi) (bounded i hi) (allowed i hi)
  have pay:=raw L _ (e+1+entry.length) r n words s distinct bounds normal width proof thick priced
  rw [List.length_append];omega

#print axioms uniform
#print axioms raw
end PhysicalRouteBill
