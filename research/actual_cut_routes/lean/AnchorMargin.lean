import AnchorPacketRaw
/-! A positive cut is only required for locally feasible positive
targets. When the surplus contains at least two atoms, a mark inside
the target can be spent: that row still increases its true preimage. -/
namespace AnchorMargin
open Finset AnchorPackets
open scoped Classical
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
variable {Z : K → Type*} [∀k,Fintype (Z k)] [∀k,Nonempty (Z k)]
variable (n : K → I → ℕ) (mix : K → ℚ) (f : ∀k,Z k → I → I) (p : ∀k,Z k → I) (ν : ∀k,Z k → ℚ)

/-- A possible positive target consists of B inside the batch support
and exactly q points outside it. -/
def feasible (σ : I → ℚ) (S B : Finset I) (q : ℕ) :=
    ∃O : Finset I,O⊆Sᶜ ∧ O.card=q ∧ 0<value σ B+value σ O

def localCuts := ∀k (B : Finset I) (q : ℕ),B.Nonempty → B⊆support (n k) → B≠support (n k) →
    feasible (drift n mix) (support (n k)) B q →
    B.card+q<Fintype.card I → B.card+q<capacity (n k) B →
    ((0:ℚ)<∑z∈univ.filter (fun z : Z k => p k z∉B),ν k z*value (drift n mix) (pull (f k z) B)) ∨
    (0:ℚ)<∑z∈univ.filter (fun z : Z k => B.card+q+(if p k z∈B then 1 else 0)<capacity (n k) B),
      ν k z*value (drift n mix) (pull (f k z) B)

theorem extend (mixPos : ∀k,0≤ mix k) (mixOne : ∑k : K,mix k=1) (mass : ∀k,capacity (n k) univ=Fintype.card I+1)
    (raw : ∀k z,marked (f k z) (p k z) (n k)) (νpos : ∀k z,0≤ν k z)
    (cuts : localCuts n mix f p ν) (T : Finset I) (room : T.card<Fintype.card I) (ok : 0<value (drift n mix) T) :
    ∃(k : K) (z : Z k),T.card<(pull (f k z) T).card ∧ 0<value (drift n mix) (pull (f k z) T):=by
  classical
  obtain ⟨k,large⟩:=batch n mix mixPos mixOne T ok
  let S:=support (n k)
  by_cases full : S⊆T
  · let z : Z k:=Classical.choice inferInstance
    have everything : pull (f k z) T=univ:=eq_univ_of_forall (fun i => mem_filter.mpr ⟨mem_univ _,full (outputIn (raw k z) _)⟩)
    exact ⟨k,z,by simpa [everything] using room,by rw [everything,whole n mix mixOne mass];norm_num⟩
  let B:=T∩S
  let O:=T\S
  have split : B∪O=T:=by ext x;simp [B,O];tauto
  have dis : Disjoint B O:=disjoint_left.mpr (fun _ hb ho => (mem_sdiff.mp ho).2 (mem_inter.mp hb).2)
  have sz : B.card+O.card=T.card:=by rw [←card_union_of_disjoint dis,split]
  have proper : B≠S:=fun eq => full (eq ▸ (inter_subset_left : B⊆T))
  have feasibleT : feasible (drift n mix) S B O.card:=by
    refine ⟨O,fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,rfl,?_⟩
    change 0<(∑x∈B,_)+(∑x∈O,_)
    rw [←sum_union dis,split];exact ok
  have count : capacity (n k) B=capacity (n k) T:=by
    have abs : ∑x∈O,n k x=0:=by
      apply sum_eq_zero;intro x hx
      have outside:= (mem_sdiff.mp hx).2
      have notx : ¬0<n k x:=fun h => outside (mem_filter.mpr ⟨mem_univ _,h⟩);omega
    change (∑x∈B,n k x)=∑x∈T,n k x
    rw [←split,sum_union dis,abs,add_zero]
  have sum:=cuts k B O.card (part T large) inter_subset_right proper feasibleT (by omega) (by omega)
  rw [sz,count] at sum
  by_contra! none
  have noGood (z : Z k) (test : T.card+(if p k z∈B then 1 else 0)<capacity (n k) T) :
      ν k z*value (drift n mix) (pull (f k z) B)≤0:=by
    have ps:=markIn (raw k z)
    have sameMark : p k z∈B ↔ p k z∈T:=by simp [B,S,ps]
    simp only [sameMark] at test
    have actualCount:=actual (raw k z) T
    have gain : T.card<(pull (f k z) T).card:=by omega
    have same : pull (f k z) T=pull (f k z) B:=by ext i;simp [B,S,pull,outputIn (raw k z) i]
    rw [←same]
    exact mul_nonpos_of_nonneg_of_nonpos (νpos _ _) (none k z gain)
  rcases sum with markedSum|wide
  · apply (not_lt_of_ge (Finset.sum_nonpos _)) markedSum
    intro z hz;apply noGood
    rw [if_neg (mem_filter.mp hz).2,Nat.add_zero];exact large
  · exact (not_lt_of_ge (Finset.sum_nonpos (fun z hz => noGood z (mem_filter.mp hz).2))) wide

theorem includes (cuts : AnchorPacketRaw.positiveCuts n mix f p ν) : localCuts n mix f p ν:=by
  intro k B q non sub proper _ _ _
  exact Or.inl (cuts k B non sub proper)

theorem route {A Q : Type*} (M : DFA A Q) (e : I → Q) (v : List A)
    (entry : ∀q,∃i : I,M.evalFrom q v=e i) (u : ∀k,Z k → List A) (L : ℕ)
    (real : ∀k z,(u k z).length≤L ∧ ∀i,M.evalFrom (e i) (u k z)=e (f k z i))
    (mixPos : ∀k,0≤ mix k) (mixOne : ∑k : K,mix k=1) (mass : ∀k,capacity (n k) univ=Fintype.card I+1)
    (raw : ∀k z,marked (f k z) (p k z) (n k)) (νpos : ∀k z,0≤ν k z)
    (cuts : localCuts n mix f p ν) :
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
    obtain ⟨k,z,grow,pos⟩:=extend n mix f p ν mixPos mixOne mass raw νpos cuts T room good
    exact ⟨u k z,pull (f k z) T,⟨k,z,rfl⟩,(real k z).1,subset_univ _,pos,grow,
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
end AnchorMargin
