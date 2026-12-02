import SignedDouble

/-! First singularity at depth k+1 in two nearly full physical pools.
The original table either loses two ranks in one short prefix, or the
same missing block furnishes a complete priced reset word. -/
namespace SparseGate
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition PoolEscape
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem boundary {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (onto : Function.Surjective c) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (j k : ℕ) (jk : j≤k) (splitRoom : Fintype.card Q<Fintype.card I+2*k+j)
    (crossRoom : Fintype.card Q<Fintype.card I+2*(k+1)) (layerRoom : Fintype.card Q<Fintype.card I+3*k)
    (faith : ∀ w : List α,w.length≤k → Function.Injective (row M e c w))
    (notFull : ¬∀ i : I,MulAction.orbit (Subgroup.closure (gen M e c k)) i=Set.univ)
    (v : List α) (vl : v.length≤k+1) (bad : ¬Function.Injective (row M e c v)) :
    Result M t.length (Fintype.card I) (j+t.length) (k+1+t.length) (Fintype.card Q-(Fintype.card I-1)+t.length) := by
  classical
  let A := j+t.length
  let F := k+1+t.length
  let Z := Fintype.card Q-(Fintype.card I-1)+t.length
  let s := row M e c v
  have sr := PhysicalCut.castRow M e c t entry v (k+1) vl
  rcases GateBlockGeometry.classify s bad with low|cert
  · obtain ⟨w,rr,wl⟩ := BoundaryOutput.enter M e c t entry s F sr
    exact Or.inl ⟨w,by omega,by dsimp [F] at wl;omega⟩
  let S := Classical.choice cert
  obtain ⟨B,bn,cn,inv,nb,nc⟩ := TwoPoolPartition.partition M reach e c ei onto t entry j k jk splitRoom faith notFull
  have derive (O : Finset I) (mO : S.missed∈O) (on : O.Nonempty) (dn : Oᶜ.Nonempty) (oi : Invar M e c k O)
      (nav : Nav M e O A) (esc : CanExit M e O A) (other : Nav M e Oᶜ A) : Result M t.length (Fintype.card I) A F Z := by
    by_cases inc : O⊆S.ker
    swap
    · obtain ⟨p,rp,out⟩ := esc S.missed mO _ inc
      rw [S.size] at rp
      exact BoundaryOutput.quick M e c t entry s s S S A F Z sr sr p rp out
    have oc := card_le_card inc
    rw [S.size] at oc
    by_cases one : O.card=1
    · obtain ⟨x,equal⟩ := card_eq_one.mp one
      have mx : S.missed=x := mem_singleton.mp (equal ▸ mO)
      have ed : Oᶜ=univ.erase S.missed := by ext z;simp [equal,mx]
      rw [ed] at dn other
      exact SignedSingleton.resolve M reach e c ei onto t entry s S A F sr (inc mO) dn other
    have two : O.card=2 := by have pos := on.card_pos;omega
    have ker : S.ker=O := (eq_of_subset_of_card_le inc (by rw [two,S.size])).symm
    obtain ⟨w,wl,cross⟩ := PhysicalCut.cross M reach e c ei onto O on dn (k+1) crossRoom
    have zw := PhysicalCut.castRow M e c t entry w (k+1) wl
    have stay := PhysicalCut.retains M reach e c ei onto O dn k oi faith layerRoom two
    exact SignedDouble.resolve M e c t entry s (row M e c w) S O ker mO A F Z sr zw nav other esc
      (stay v vl) (stay w wl) cross
  by_cases inB : S.missed∈B
  · exact derive B inB bn cn inv nb.1 nb.2 nc.1
  · have cd : Invar M e c k Bᶜ := by intro w wl x;simp [inv w wl x]
    exact derive Bᶜ (mem_compl.mpr inB) cn (by simpa using bn) cd nc.1 nc.2 (by simpa using nb.1)

#print axioms boundary
end SparseGate
