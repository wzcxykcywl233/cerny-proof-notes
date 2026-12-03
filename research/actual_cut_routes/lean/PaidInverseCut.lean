import PricedInverseRoute
import PaidPartition
import SaturatedSeparation

/-! A target which cuts a bidirectionally paid pair has an actual short
extension. The rows count genuine preimages on the physical core. -/
namespace PaidInverseCut
open Finset SaturatedRows CoarsePaid PricedInverseRoute
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q)

theorem readAtom (T : Finset Q) (q : Q) : SaturatedSeparation.probe T (atom q)=if q∈T then 1 else 0 := by
  classical
  simp [SaturatedSeparation.probe,LinearMap.sum_apply,Finsupp.lapply_apply,atom,Finsupp.single_apply]

theorem countRaw (T : Finset Q) (g : Q → Q) :
    SaturatedSeparation.probe T (tally fun i : R => g i.val)=((R.filter fun q => g q∈T).card : ℚ) := by
  classical
  let S:=univ.filter fun i : R => g i.val∈T
  have asImage : S.image Subtype.val=R.filter fun q => g q∈T := by
    ext q
    constructor
    · rintro h
      obtain ⟨i,yes,rfl⟩:=mem_image.mp h
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp yes).2⟩
    · intro h
      obtain ⟨inside,hit⟩:=mem_filter.mp h
      exact mem_image.mpr ⟨⟨q,inside⟩,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩
  rw [←asImage,card_image_of_injective _ Subtype.val_injective]
  simp [tally,map_sum,readAtom,←Finset.sum_filter,S]

theorem expand (T : Finset Q) (sub : T⊆R) (U : ℕ) (i k : R) (hi : i.val∈T) (hk : k.val∉T)
    (root : Paid M (Subtype.val : R → Q) (Set.range (Subtype.val : R → Q)) U (atom i.val-atom k.val)) :
    ∃u : List A,u.length≤U ∧ Within M (↑R) u ∧ T.card<(pre M R u T).card := by
  classical
  have positive : 0<SaturatedSeparation.probe T (atom i.val-atom k.val) := by simp [map_sub,readAtom,hi,hk]
  obtain ⟨u,price,closed,more⟩:=CoarsePaid.realize root (SaturatedSeparation.probe T) positive
  have fix : R.filter (fun q => id q∈T)=T:=by ext q;simp;exact fun h => sub h
  have raw : SaturatedSeparation.probe T (tally (row M (Subtype.val : R → Q) u))=
      ((pre M R u T).card : ℚ) :=countRaw R T (fun q => M.evalFrom q u)
  have orig : SaturatedSeparation.probe T (tally (Subtype.val : R → Q))=(T.card : ℚ) :=by
    have read:=countRaw R T id
    rw [fix] at read
    exact read
  rw [diff,map_sub,raw,orig] at more
  have grow : (T.card : ℚ)<((pre M R u T).card : ℚ):=by linarith
  have eq : Set.range (Subtype.val : R → Q)=(↑R : Set Q):=by ext q;simp
  exact ⟨u,price,eq ▸ closed,by exact_mod_cast grow⟩

theorem reset (v : List A) (entry : ∀q,M.evalFrom q v∈R) (L K special : ℕ)
    (normal width : ℕ → ℕ) (cost : ∀i∈range L,normal i*2^i ≤ K)
    (thick : ∀i∈range L,2^i ≤ width i)
    (cuts : ∀T : Finset Q,T⊆R → T.Nonempty → T.card<R.card → ∃i k : R,
      i.val∈T ∧ k.val∉T ∧ Paid M (Subtype.val : R → Q) (Set.range (Subtype.val : R → Q))
        (∑ j∈range L,(normal j+if width j∣T.card then special else 0)) (atom i.val-atom k.val)) :
    ∃z : List A,M.IsSynchronizingWord z ∧ z.length≤v.length+2*R.card*K+2*R.card*special := by
  apply PricedInverseRoute.uniform M R v entry L K special normal width cost thick
  intro T sub has sm
  obtain ⟨i,k,pos,neg,pair⟩:=cuts T sub has sm
  exact expand M R T sub _ i k pos neg pair

#print axioms expand
#print axioms reset
end PaidInverseCut
