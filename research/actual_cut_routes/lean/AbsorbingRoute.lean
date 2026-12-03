import DepthPools
import SaturatedRaw

/-! A reachable absorbing state pays at most N-1 physical letters per
remaining image point. No rank-specific menu is used. -/
namespace AbsorbingRoute
open Finset SaturatedRaw
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem path (M : DFA A Q) (x z : Q) (reach : ∃ u : List A,M.evalFrom x u=z) :
    ∃ w : List A,w.length≤Fintype.card Q-1 ∧ M.evalFrom x w=z := by
  classical
  by_contra! miss
  have hc : 0<Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  have size:=DepthPools.growing M {x} ({z}ᶜ : Finset Q) (Fintype.card Q-1) (by
    intro q h w wl;rw [mem_singleton.mp h];exact mem_compl.mpr (fun eq => miss w wl (mem_singleton.mp eq))) (by
    obtain ⟨u,hit⟩:=reach
    exact ⟨x,mem_singleton_self _,u,fun h => (mem_compl.mp h) (mem_singleton.mpr hit)⟩)
  rw [card_singleton,card_compl,card_singleton] at size;omega

theorem compress (M : DFA A Q) (z : Q) (fixed : ∀ w : List A,M.evalFrom z w=z)
    (reach : ∀ q,∃ u : List A,M.evalFrom q u=z) (S : Finset Q) (zin : z∈S) :
    ∃ w : List A,w.length≤(S.card-1)*(Fintype.card Q-1) ∧ ∀ i∈S,M.evalFrom i w=z := by
  classical
  generalize hn : S.card=n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases same : ∀ i∈S,i=z
    · exact ⟨[],by simp,fun i hi => same i hi⟩
    push_neg at same
    obtain ⟨i,hi,ne⟩:=same
    obtain ⟨v,vl,hit⟩:=path M i z (reach i)
    let T:=S.image (fun q => M.evalFrom q v)
    have tz : z∈T := hit ▸ mem_image_of_mem _ hi
    have fewer : T.card<S.card := by
      apply lt_of_le_of_ne card_image_le
      intro eq;exact ne (card_image_iff.mp eq hi zin (hit.trans (fixed v).symm))
    have tc : 0<T.card:=card_pos.mpr ⟨z,tz⟩
    obtain ⟨s,sl,done⟩:=ih T.card (fewer.trans_le hn.le) T tz rfl
    refine ⟨v++s,?_,?_⟩
    · rw [List.length_append]
      have step : T.card≤n-1 := by omega
      have cnt : T.card-1+1=T.card := by omega
      have bound:=Nat.mul_le_mul_right (Fintype.card Q-1) step
      rw [←cnt,add_mul,one_mul] at bound
      omega
    · intro q h;rw [DFA.evalFrom_of_append];exact done _ (mem_image_of_mem _ h)

theorem raw (M : DFA A Q) (v : List A) (z : Q) (fixed : ∀ w : List A,M.evalFrom z w=z)
    (reach : ∀ q,∃ u : List A,M.evalFrom q u=z) :
    ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤v.length+((img M v).card-1)*(Fintype.card Q-1) := by
  classical
  have iz : z∈img M v := (fixed v) ▸ mem_image_of_mem _ (mem_univ z)
  obtain ⟨s,sl,done⟩:=compress M z fixed reach (img M v) iz
  exact ⟨v++s,⟨z,fun q => (DFA.evalFrom_of_append ..).trans (done _ (mem_image_of_mem _ (mem_univ q)))⟩,by simp;omega⟩

#print axioms raw
end AbsorbingRoute
