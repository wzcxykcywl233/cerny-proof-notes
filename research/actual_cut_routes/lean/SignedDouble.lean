import GateBlockGeometry
import SignedSingleton

/-! The two-label trapped orbit. A crossing singular row gives an immediate
second drop. A crossing permutation brings an outside survivor to the kernel
alongside the designated inside one. -/
namespace SignedDouble
open Finset PoolRows DefectRow BoundaryOutput TwoPoolPartition PoolEscape
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (e : I → Q) (c : Q → I) (t : List α) (entry : ∀ q,M.evalFrom q t=e (c q))
    (s z : I → I) (S : Witness s) (O : Finset I) (ker : S.ker=O) (mO : S.missed∈O)
    (A F Z : ℕ) (sr : Row M e s F) (zr : Row M e z F)
    (nav : Nav M e O A) (other : Nav M e Oᶜ A) (esc : CanExit M e O A)
    (stayS : ∃ i∈O,s i∈O) (stayZ : ∃ i∈O,z i∈O) (cross : ¬∀ i,z i∈O ↔ i∈O) :
    Result M t.length (Fintype.card I) A F Z := by
  classical
  have oc : O.card=2 := ker ▸ S.size
  obtain ⟨b,hb,coll,perm⟩ := GateBlockGeometry.block s S O ker mO stayS
  by_cases bij : Function.Injective z
  · let p := Equiv.ofBijective z (Finite.injective_iff_bijective.mp bij)
    obtain ⟨a,ha,za⟩ := GateBlockGeometry.crosses_in p O cross
    obtain ⟨j,hj,zj⟩ := stayZ
    obtain ⟨g,rg,one⟩ := DoublePointPool.reset M e O oc b j a hb hj ha s z A F sr zr coll perm zj za nav other
    have inside : univ.image s⊆insert b Oᶜ := by
      intro q hq;obtain ⟨x,_,rfl⟩ := mem_image.mp hq
      by_cases hx : x∈O
      · simp [coll _ hx]
      · apply mem_insert_of_mem;rw [←perm];exact mem_image_of_mem s (mem_compl.mpr hx)
    obtain ⟨v,sync,bl⟩ := BoundaryOutput.done M e c t entry s g F _ sr rg _ inside one
    refine Or.inr ⟨v,sync,Or.inr ?_⟩
    have cs : Oᶜ.card=Fintype.card I-2 := by rw [card_compl,oc]
    have pop : 2≤Fintype.card I := oc ▸ O.card_le_univ
    have is : (insert b Oᶜ).card=Fintype.card I-1 := by rw [card_insert_of_notMem (by simpa using hb),cs];omega
    simpa only [cs,is] using bl
  rcases GateBlockGeometry.classify z bij with low|cert
  · obtain ⟨v,rr,vl⟩ := BoundaryOutput.enter M e c t entry z F zr
    exact Or.inl ⟨v,by omega,by omega⟩
  let G := Classical.choice cert
  by_cases inc : O⊆G.ker
  swap
  · obtain ⟨p,rp,out⟩ := esc S.missed mO _ inc
    rw [G.size] at rp
    exact BoundaryOutput.quick M e c t entry s z S G A F Z sr zr p rp out
  have equal : G.ker=O := (eq_of_subset_of_card_le inc (by rw [G.size,oc])).symm
  by_cases gm : G.missed∈O
  swap
  · have idr : Row M e (1 : Equiv.Perm I) (2*A) := ⟨[],by simp,fun _ => rfl⟩
    exact BoundaryOutput.quick M e c t entry z s G S A F Z zr sr 1 idr (by simpa [ker] using gm)
  obtain ⟨j,hj,collapse,same⟩ := GateBlockGeometry.block z G O equal gm stayZ
  exact (cross (by
    intro i
    constructor
    · intro h;by_contra no
      have outside : z i∈Oᶜ := by rw [←same];exact mem_image_of_mem z (mem_compl.mpr no)
      exact (mem_compl.mp outside) h
    · intro hi;rw [collapse i hi];exact hj)).elim

#print axioms resolve
end SignedDouble
