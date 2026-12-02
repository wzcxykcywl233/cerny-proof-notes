import RouteIteration

/-! One omitted label fixed by the cheap permutations. Route one survivor
through the omitted label and a second through the other kernel point. -/
namespace SinglePointPool
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

def price (d A Z F k : ℕ) := (d-k)*A+Z+(d-(k-1))*A+F

theorem drop {α Q : Type*} (M : DFA α Q) (e : I → Q) (m y a : I)
    (h z : I → I) (A Z F : ℕ) (hr : Row M e h F) (zr : Row M e z Z)
    (ym : y≠m) (am : a≠m) (merge : h m=h y) (miss : ∀ x,h x≠m) (exit : z a=m)
    (nav : Nav M e (univ.erase m) A) (X : Finset I) (sub : X⊆univ.erase m) (k : 2≤X.card) :
    ∃ f : I → I,Row M e f (price (univ.erase m).card A Z F X.card) ∧
      (X.image f).card<X.card ∧ X.image f⊆univ.erase m := by
  classical
  let D := univ.erase m
  have non : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,rp,_,ap⟩ := nav X non sub a (mem_erase.mpr ⟨am,mem_univ _⟩)
  let Y := (X.image p).image z
  have ymY : m∈Y := exit ▸ mem_image_of_mem z ap
  have cardY : Y.card≤X.card := card_image_le.trans card_image_le
  have ends (U : Finset I) : U.image h⊆D := by
    intro q hq;obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_erase.mpr ⟨miss i,mem_univ _⟩
  by_cases low : Y.card<X.card
  · obtain ⟨w,wl,act⟩ := comp (comp rp zr) hr
    refine ⟨h ∘ z ∘ p,⟨w,by unfold price;omega,act⟩,?_,?_⟩
    · simpa [Y,image_image,Function.comp_def] using (card_image_le (f:=h) (s:=Y)).trans_lt low
    · simpa [Y,image_image,Function.comp_def] using ends Y
  let U := Y.erase m
  have uc : U.card=X.card-1 := by rw [show U.card=Y.card-1 from card_erase_of_mem ymY];omega
  have un : U.Nonempty := card_pos.mp (by omega)
  have ud : U⊆D := fun i hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
  obtain ⟨q,rq,keep,hy⟩ := nav U un ud y (mem_erase.mpr ⟨ym,mem_univ _⟩)
  have qm : q m=m := by
    by_contra ne
    exact notMem_erase m univ ((keep m).mp (mem_erase.mpr ⟨ne,mem_univ _⟩))
  let V := Y.image q
  have vm : m∈V := qm ▸ mem_image_of_mem q ymY
  have vy : y∈V := image_subset_image (erase_subset m Y) hy
  have sm : (V.image h).card<V.card := by
    by_contra! ge
    exact ym ((injOn_of_card_image_eq (le_antisymm card_image_le ge)) vy vm merge.symm)
  have eq : V.card=Y.card := card_image_of_injective _ q.injective
  obtain ⟨w,wl,act⟩ := comp (comp (comp rp zr) rq) hr
  refine ⟨h ∘ q ∘ z ∘ p,⟨w,by simpa [price,uc] using wl,act⟩,?_,?_⟩
  · simpa [V,Y,image_image,Function.comp_def] using sm.trans_le (eq ▸ cardY)
  · simpa [V,Y,image_image,Function.comp_def] using ends V

theorem reset {α Q : Type*} (M : DFA α Q) (e : I → Q) (m y a : I)
    (h z : I → I) (A Z F : ℕ) (hr : Row M e h F) (zr : Row M e z Z)
    (ym : y≠m) (am : a≠m) (merge : h m=h y) (miss : ∀ x,h x≠m) (exit : z a=m)
    (nav : Nav M e (univ.erase m) A) :
    ∃ g : I → I,Row M e g (RouteIteration.bank (price (univ.erase m).card A Z F) (univ.erase m).card) ∧
      ((univ.erase m).image g).card≤1 :=
  RouteIteration.run M e (fun X => X⊆univ.erase m) _
    (fun X sub k => drop M e m y a h z A Z F hr zr ym am merge miss exit nav X sub k) _ (by rfl)

#print axioms reset
end SinglePointPool
