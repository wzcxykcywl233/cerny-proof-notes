import BlockShellBudget
import CoarsePaid

/-! An arbitrary representative may be chosen for the next multivalued
edge. The physical interpretation propagates an entire paid clique and
joins it to a whole old block at an actual intersection. -/
namespace PaidBlockWalk
open Finset SaturatedRows CoarsePaid MarkedPrices PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

noncomputable def block (x : C) : Finset I:=univ.filter (fun i => E i=x)
@[simp] theorem mem_block (x : C) (i : I) : i∈block E x ↔ E i=x := by
  classical
  simp [block]

def clique (L : ℕ) (T : Finset I) := ∀ i∈T,∀ k∈T,
  Paid M e (Set.range e) L (atom (e i)-atom (e k))

theorem increase {L U : ℕ} (le : L≤U) {T : Finset I} (old : clique M e L T) : clique M e U T :=
  fun i hi k hk => CoarsePaid.mono (old i hi k hk) le

theorem join (L : ℕ) {S T : Finset I} (p : clique M e L S) (q : clique M e L T)
    (z : I) (inS : z∈S) (inT : z∈T) : clique M e L (S∪T) := by
  intro i hi k hk
  have toZ : Paid M e (Set.range e) L (atom (e i)-atom (e z)) := by
    rcases mem_union.mp hi with a | b
    · exact p i a z inS
    · exact q i b z inT
  have fromZ : Paid M e (Set.range e) L (atom (e z)-atom (e k)) := by
    rcases mem_union.mp hk with a | b
    · exact p z inS k a
    · exact q z inT k b
  simpa only [sub_add_sub_cancel] using Paid.add toZ fromZ

theorem transportClique {L : ℕ} {T : Finset I} (paid : clique M e L T) (z : List A)
    (g : I → I) (inject : Function.Injective g) (real : ∀i,M.evalFrom (e i) z=e (g i)) :
    clique M e (L+z.length) (T.image g) := by
  classical
  have same : row M e z=e ∘ g:=funext real
  have zero : diff M e z=0 := by
    rw [diff,same,sub_eq_zero]
    change (∑ i,atom (e (g i)))=_
    exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp inject)) (fun i => atom (e i))
  have closed : Within M (Set.range e) z := by
    rintro _ ⟨i,rfl⟩;exact ⟨g i,(real i).symm⟩
  have back : Paid M e (Set.range e) L (-(diff M e z)) := by rw [zero,neg_zero];exact .zero
  intro p hp q hq
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
  obtain ⟨k,hk,rfl⟩:=mem_image.mp hq
  have val:=CoarsePaid.transport z closed back (paid i hi k hk)
  simpa only [map_sub,push_atom,real] using val

theorem propagate {J : ℕ} (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v)
    (one : ∀u : Window A J,Function.Injective (ret M e c u.val))
    (L : ℕ) (old : ∀b : C,clique M e L (block E b))
    (w : List (Letter E A J)) (x : C) (T : Finset I) (inside : block E x ⊆ T)
    (cert : clique M e L T) :
    ∃ U : Finset I,T.card≤U.card ∧ block E ((table M e c E J).evalFrom x w) ⊆ U ∧
      clique M e (L+cost (fun a : Letter E A J => v.length+a.1.val.length) w) U := by
  induction w generalizing L x T with
  | nil => exact ⟨T,le_rfl,inside,by simpa using cert⟩
  | cons a w ih =>
    let g:=ret M e c a.1.val
    let z:=a.1.val++v
    let y:=(table M e c E J).step x a
    let U:=(T.image g)∪(block E y)
    have real (i : I) : M.evalFrom (e i) z=e (g i) := by
      rw [DFA.evalFrom_of_append,←decoder];rfl
    have trans:=transportClique M e cert z g (one a.1) real
    have hit : g (a.2.val x) ∈ T.image g := mem_image_of_mem g (inside ((mem_block E _ _).mpr (a.2.property x)))
    have reached : g (a.2.val x) ∈ block E y := (mem_block E _ _).mpr rfl
    have olds (b : C):=increase M e (Nat.le_add_right L z.length) (old b)
    have richer : clique M e (L+z.length) U:=join M e _ trans (olds y) _ hit reached
    have contains : block E y ⊆ U:=subset_union_right
    have size : T.card≤U.card:=by
      rw [←card_image_of_injective T (one a.1)]
      exact card_le_card subset_union_left
    obtain ⟨V,big,terminal,has⟩:=ih _ olds y U contains richer
    refine ⟨V,size.trans big,terminal,?_⟩
    have eq : L+z.length+cost (fun a : Letter E A J => v.length+a.1.val.length) w =
        L+cost (fun a : Letter E A J => v.length+a.1.val.length) (a::w) := by
      simp [z,cost_cons,Nat.add_assoc,Nat.add_comm]
    rw [←eq];exact has

theorem priced [Fintype Q] [DecidableEq Q] (onto : Function.Surjective E) (inj : Function.Injective e)
    (J h : ℕ) (v : List A) (decoder : ∀q,e (c q)=M.evalFrom q v) (pos : 0<h)
    (coh : coherent M e c E (J+1) h) (conn : ∀x y,name M e c E (J+1) x=name M e c E (J+1) y)
    (perms : ∀a : Window A (J+1),Function.Injective (ret M e c a.val))
    (L : ℕ) (old : ∀b : C,clique M e L (block E b)) (x y : C) (T : Finset I)
    (inside : block E x ⊆ T) (cert : clique M e L T) :
    ∃ U : Finset I,T.card≤U.card ∧ block E y ⊆ U ∧
      clique M e (L+(Fintype.card C-1)*(v.length+1)+(Fintype.card Q-Fintype.card I)/h) U := by
  obtain ⟨w,hits,bound⟩:=price M e c E onto inj J h v.length pos coh conn perms x y
  obtain ⟨U,big,cov,paid⟩:=propagate M e c E v decoder perms L old w x T inside cert
  exact ⟨U,big,hits ▸ cov,increase M e (by omega) paid⟩

#print axioms propagate
#print axioms priced
end PaidBlockWalk
