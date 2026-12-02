import InnovationTagged

/-! Joint source support of actual transition changes. Each surviving tag
charges the physical waiting states assigned to its sources. -/
namespace InnovationSupport
open Finset Module InnovationColumns InnovationTagged InnovationMasks
variable {I A J Q α : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]

def supported (E : Finset I) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ i,i∉E → x i=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy i hi;simp [hx i hi,hy i hi]
  smul_mem' := by intro r x hx i hi;simp [hx i hi]

theorem dimension (E : Finset I) : finrank ℝ (supported E) ≤ E.card := by
  let restrict : supported E →ₗ[ℝ] (E → ℝ) := {
    toFun := fun x i => x.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective restrict := by
    intro x y eq
    apply Subtype.ext;funext i
    by_cases hi : i∈E
    · exact congrFun eq ⟨i,hi⟩
    · exact (x.property i hi).trans (y.property i hi).symm
  simpa [finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective (f:=restrict) inj

theorem cover (E : Finset I) (f g : I → I) (same : ∀ i,i∉E → f i=g i) :
    LinearMap.range (operator f-operator g) ≤ supported E := by
  rintro x ⟨v,rfl⟩ i outside
  change v (f i)-v (g i)=0
  rw [same i outside,sub_self]

theorem reset (M : DFA α Q) (e : I → Q) (v : List α) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (f repairs : A → I → I) (m : I → ℕ) (pos : ∀ i,0 < m i) (on : J → A → Bool) (E : J → Finset I)
    (cheap : ∀ g,¬free on g → operator (repairs g)∈Algebra.adjoin ℝ ((fun u => operator (f u)) '' {u | free on u}))
    (same : ∀ g j,on j g=true → ∀ i,i∉E j → f g i=repairs g i)
    (family : InnovationOnePrice.Family f m) (allowed : ∀ g z,0<family.prob g z → ∀ j,on j z=true → on j g=true)
    (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z) (a : ℕ) (delta : J → ℕ)
    (raw : ∀ g,∃ u : List α,u.length ≤ price a delta on g ∧ ∀ i,M.evalFrom (e i) u=e (f g i)) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+(mass m univ-m x)*((Fintype.card I-1)*a+∑ j,(E j).card*delta j) := by
  let D j := supported (E j)
  let control : Control f on D := ⟨fun g => operator (repairs g),cheap,fun g j yes => cover _ _ _ (same g j yes)⟩
  obtain ⟨w,hw,wl⟩ := InnovationTagged.reset M e v enters f m pos on D control family allowed sync a delta raw x
  have less (j : J) : min (Fintype.card I-1) (finrank ℝ (D j)) ≤ (E j).card :=
    (min_le_right _ _).trans (dimension _)
  have bound := Nat.add_le_add_left (sum_le_sum (s:=univ) (fun j _ => Nat.mul_le_mul_right (delta j) (less j))) ((Fintype.card I-1)*a)
  exact ⟨w,hw,wl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

theorem rawLocal [Fintype Q] [DecidableEq J] (M : DFA α Q) (e : I → Q) (v : List α) (vl : v.length ≤ 1)
    (enters : ∀ q,∃ i,M.evalFrom q v=e i) (f : A → I → I) (tag : A → J) (E : J → Finset I) (delay : J → ℕ)
    (outside : ∀ g i,i∉E (tag g) → f g i=i) (family : InnovationOnePrice.Family f (fun _ => 1))
    (grouped : ∀ g z,0<family.prob g z → tag g=tag z) (sync : ∃ w : List A,∃ z,∀ i,walk f i w=z)
    (raw : ∀ g,∃ u : List α,u.length ≤ 1+delay (tag g) ∧ ∀ i,M.evalFrom (e i) u=e (f g i))
    (room : Fintype.card I+∑ j,(E j).card*delay j ≤ Fintype.card Q) (x : I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ 1+(Fintype.card I-1)*(Fintype.card Q-1) := by
  classical
  let on (j : J) (g : A) := decide (tag g=j)
  have cheap (g : A) (_ : ¬free on g) : operator (id : I → I)∈Algebra.adjoin ℝ ((fun u => operator (f u)) '' {u | free on u}) := by
    change (1 : Module.End ℝ (I → ℝ))∈_
    exact one_mem _
  have local' (g : A) (j : J) (yes : on j g=true) (i : I) (abs : i∉E j) : f g i=id i := by
    have eq : tag g=j := of_decide_eq_true yes
    exact outside g i (eq ▸ abs)
  have allowed (g z : A) (p : 0<family.prob g z) (j : J) (yes : on j z=true) : on j g=true := by
    simpa [on,grouped g z p] using yes
  have prices (g : A) : price 1 delay on g=1+delay (tag g) := by simp [price,bits,on,Finset.sum_ite_eq,ite_mul]
  obtain ⟨w,hw,wl⟩ := reset M e v enters f (fun _ => id) (fun _ => 1) (by simp) on E cheap local' family allowed sync 1 delay
    (by intro g;simpa [prices] using raw g) x
  simp [mass] at wl
  have rk : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨x⟩
  have mult := Nat.mul_le_mul_left (Fintype.card I-1)
    (show Fintype.card I-1+∑ j,(E j).card*delay j ≤ Fintype.card Q-1 by omega)
  exact ⟨w,hw,by omega⟩

#print axioms reset
#print axioms rawLocal
end InnovationSupport
