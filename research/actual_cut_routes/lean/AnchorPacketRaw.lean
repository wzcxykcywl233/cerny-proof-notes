import AnchorPackets
import AnchorIteration
/-! Physical reset by single-mark packets of original core returns.
Neither a group, a physical lift, nor an injective return is required. -/
namespace AnchorPacketRaw
open Finset AnchorPackets
open scoped Classical
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
variable {Z : K → Type*} [∀k,Fintype (Z k)] [∀k,Nonempty (Z k)]
variable (n : K → I → ℕ) (mix : K → ℚ) (f : ∀k,Z k → I → I) (p : ∀k,Z k → I) (ν : ∀k,Z k → ℚ)

def positiveCuts := ∀k (B : Finset I),B.Nonempty → B⊆support (n k) → B≠support (n k) →
    (0:ℚ)<∑z∈univ.filter (fun z : Z k => p k z∉B),ν k z*value (drift n mix) (pull (f k z) B)

theorem extend (mixPos : ∀k,0≤ mix k) (mixOne : ∑k : K,mix k=1) (mass : ∀k,capacity (n k) univ=Fintype.card I+1)
    (raw : ∀k z,marked (f k z) (p k z) (n k)) (νpos : ∀k z,0≤ν k z)
    (cuts : positiveCuts n mix f p ν) (T : Finset I) (room : T.card<Fintype.card I) (ok : 0<value (drift n mix) T) :
    ∃(k : K) (z : Z k),T.card<(pull (f k z) T).card ∧ 0<value (drift n mix) (pull (f k z) T):=by
  classical
  obtain ⟨k,large⟩:=batch n mix mixPos mixOne T ok
  by_cases full : support (n k)⊆T
  · let z : Z k:=Classical.choice inferInstance
    have everything : pull (f k z) T=univ:=eq_univ_of_forall (fun i => mem_filter.mpr ⟨mem_univ _,full (outputIn (raw k z) _)⟩)
    exact ⟨k,z,by simpa [everything] using room,by rw [everything,whole n mix mixOne mass];norm_num⟩
  let B:=T∩support (n k)
  have proper : B≠support (n k):=fun eq => full (eq ▸ (inter_subset_left : B⊆T))
  have pos:=cuts k B (part T large) inter_subset_right proper
  have some : ∃z : Z k,p k z∉B ∧ 0<value (drift n mix) (pull (f k z) B):=by
    by_contra! all
    exact (not_lt_of_ge (Finset.sum_nonpos (fun z hz => mul_nonpos_of_nonneg_of_nonpos (νpos _ _) (all _ (mem_filter.mp hz).2)))) pos
  obtain ⟨z,away,hz⟩:=some
  have awayT : p k z∉T:=fun mem => away (mem_inter.mpr ⟨mem,markIn (raw k z)⟩)
  have eq:=actual (raw k z) T
  simp only [if_neg awayT,Nat.add_zero] at eq
  have same : pull (f k z) T=pull (f k z) B:=by
    ext i;have hit:=outputIn (raw k z) i
    simp [pull,B,hit]
  exact ⟨k,z,eq ▸ large,same ▸ hz⟩

theorem route {A Q : Type*} (M : DFA A Q) (e : I → Q) (v : List A)
    (entry : ∀q,∃i : I,M.evalFrom q v=e i) (u : ∀k,Z k → List A) (L : ℕ)
    (real : ∀k z,(u k z).length≤L ∧ ∀i,M.evalFrom (e i) (u k z)=e (f k z i))
    (mixPos : ∀k,0≤ mix k) (mixOne : ∑k : K,mix k=1) (mass : ∀k,capacity (n k) univ=Fintype.card I+1)
    (raw : ∀k z,marked (f k z) (p k z) (n k)) (νpos : ∀k z,0≤ν k z)
    (cuts : positiveCuts n mix f p ν) :
    ∃words : List (List A),words.length≤Fintype.card I-1 ∧ (∀w∈words,∃k z,u k z=w) ∧
      M.IsSynchronizingWord (v++words.flatten) ∧ (v++words.flatten).length≤v.length+(Fintype.card I-1)*L:=by
  classical
  let σ:=drift n mix
  have total : value σ univ=1:=whole n mix mixOne mass
  have some : ∃y : I,0<σ y:=by
    by_contra! non
    have bound:=(Finset.sum_nonpos (s:=univ) (fun i _ => non i))
    change value σ univ≤0 at bound
    linarith
  obtain ⟨y,yp⟩:=some
  let Good : Finset I → Prop:=fun T => 0<value σ T
  let menu (w : List A):=∃k z,u k z=w
  have step (T : Finset I) (_ : T⊆univ) (good : Good T) (room : T.card<(univ : Finset I).card) :
      ∃(w : List A) (U : Finset I),menu w ∧ w.length≤L ∧ U⊆univ ∧ Good U ∧ T.card<U.card ∧
        ∀i∈U,∃j∈T,M.evalFrom (e i) w=e j:=by
    rw [card_univ] at room
    obtain ⟨k,z,large,pos⟩:=extend n mix f p ν mixPos mixOne mass raw νpos cuts T room good
    exact ⟨u k z,pull (f k z) T,⟨k,z,rfl⟩,(real k z).1,subset_univ _,pos,large,
      fun i h => ⟨_,(mem_filter.mp h).2,(real k z).2 _⟩⟩
  have init : Good {y}:=by simpa [Good,value] using yp
  obtain ⟨ws,count,all,cost,send⟩:=AnchorIteration.pieces M e univ Good menu L step {y} (subset_univ _) init
  rw [card_univ,card_singleton] at count cost
  refine ⟨ws,count,all,⟨e y,?_⟩,by rw [List.length_append];exact Nat.add_le_add_left cost _⟩
  intro q;obtain ⟨i,hit⟩:=entry q
  obtain ⟨j,hj,done⟩:=send i (mem_univ _)
  rw [DFA.evalFrom_of_append,hit]
  simpa only [mem_singleton.mp hj] using done

#print axioms extend
#print axioms route
end AnchorPacketRaw
