import PhysicalCut
import FiveExactPrice

/-! Original-word realizations and the compact exact bound on a transitive
five-label menu. -/
namespace RawFiveMenu
open Finset PoolRows TwoPoolPartition FiveFamilyCover
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem full {α Q I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (k : ℕ) (room : Fintype.card Q<Fintype.card I+2*k)
    (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w)) (x : I) :
    MulAction.orbit (Subgroup.closure (gen M e c k)) x=Set.univ := by
  classical
  let H := Subgroup.closure (gen M e c k)
  let O := (MulAction.orbit H x).toFinset
  have mem (i : I) : i∈O ↔ i∈MulAction.orbit H x := Set.mem_toFinset
  by_contra proper
  have on : O.Nonempty := ⟨x,(mem x).mpr (MulAction.mem_orbit_self _)⟩
  have too : Oᶜ.Nonempty := by
    obtain ⟨i,hi⟩ : ∃ i,i∉MulAction.orbit H x := by by_contra! all;exact proper (Set.eq_univ_of_forall all)
    exact ⟨i,mem_compl.mpr (fun h => hi ((mem i).mp h))⟩
  obtain ⟨w,wl,bad⟩ := PhysicalCut.cross M reach e c ei onto O on too k room
  let p := Equiv.ofBijective (row M e c w) (Finite.injective_iff_bijective.mp (faith w wl))
  have hp : p∈gen M e c k := ⟨w,wl,fun _ => rfl⟩
  let g : H := ⟨p,Subgroup.subset_closure hp⟩
  apply bad
  intro y;change g • y∈O ↔ y∈O
  rw [mem,mem,←MulAction.orbit_eq_iff,←MulAction.orbit_eq_iff,MulAction.orbit_smul]

theorem crosses (A : Set (Equiv.Perm (Fin 5)))
    (full : ∀ i : Fin 5,MulAction.orbit (Subgroup.closure A) i=Set.univ) : Crosses (fun g => g∈A) := by
  classical
  intro f ⟨x,hx⟩ ⟨y,hy⟩
  by_contra! keep
  obtain ⟨g,eq⟩ : y∈MulAction.orbit (Subgroup.closure A) x := (full x) ▸ Set.mem_univ _
  change g.val x=y at eq
  obtain ⟨w,act⟩ := positive A x g
  have stay (i : Fin 5) (u : List A) (hi : f i=true) : f ((action A x).evalFrom i u)=true := by
    induction u generalizing i with
    | nil => exact hi
    | cons b u ih => exact ih (b.val i) (by simpa using keep b.val b.property i hi)
  have gives := stay x w hx
  rw [act,eq,hy] at gives
  contradiction

theorem available {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q) (c : Q → Fin 5) (t : List α)
    (entry : ∀ q,M.evalFrom q t=e (c q)) (k : ℕ) (p : Equiv.Perm (Fin 5)) (hp : p∈gen M e c k) :
    Row M e p (k+t.length) := by
  obtain ⟨v,vl,ap⟩ := hp
  exact ⟨v++t,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,entry,ap]⟩

theorem ordinary {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q) (c : Q → Fin 5) (t : List α)
    (entry : ∀ q,M.evalFrom q t=e (c q)) (k : ℕ) (all : ∀ i : Fin 5,MulAction.orbit (Subgroup.closure (gen M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤t.length+12*(k+t.length)+4*(v.length+t.length) := by
  obtain ⟨z,zl,act⟩ := PhysicalCut.castRow M e c t entry v v.length le_rfl
  obtain ⟨u,q,work,b⟩ := transitive_five_returns M e _ (crosses _ all) (k+t.length) (available M e c t entry k) z _ act bad
  exact ⟨t++u,⟨q,fun x => by rw [DFA.evalFrom_of_append,entry,work]⟩,by simp;omega⟩

theorem exactMenu {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ u : List α,M.evalFrom x u=y) (e : Fin 5 → Q) (c : Q → Fin 5)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (k j den scale : ℕ) (jk : j≤k) (room : Fintype.card Q<5+2*k) (cheapR : Fintype.card Q<5+5*j)
    (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w))
    (p : den*(k+t.length)≤14*scale) (dc : den*(j+t.length)≤11*scale)
    (f : den*(Fintype.card Q-4+t.length)≤20*scale) :
    ∃ w : List α,M.IsSynchronizingWord (t++w) ∧ den*w.length≤217*scale := by
  let A := gen M e c k
  have all := full M reach e c ei onto k (by simpa using room) faith
  obtain ⟨w,i,wl,moves⟩ := FiveCheapBridge.nontrivial M reach e c onto j cheapR
  let g := Equiv.ofBijective (row M e c w) (Finite.injective_iff_bijective.mp (faith w (wl.trans jk)))
  have gne : g≠1 := fun eq => moves (congrArg (fun p : Equiv.Perm (Fin 5) => p i) eq)
  have gc : g∈gen M e c j := ⟨w,wl,fun _ => rfl⟩
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  obtain ⟨z,zl,act⟩ := PhysicalCut.castRow M e c t entry v v.length le_rfl
  have enough := Fintype.card_le_of_surjective c onto
  simp at enough vl
  have cost : z.length≤Fintype.card Q-4+t.length := by omega
  obtain ⟨u,q,work,b⟩ := FiveExactPrice.reset M e _ (crosses A all) (k+t.length) (j+t.length) den scale (available M e c t entry k)
    g gne (available M e c t entry j g gc) z _ act bad p dc ((Nat.mul_le_mul_left _ cost).trans f)
  exact ⟨u,⟨q,fun x => by rw [DFA.evalFrom_of_append,entry,work]⟩,b⟩

#print axioms exactMenu
end RawFiveMenu
