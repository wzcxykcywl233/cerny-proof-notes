import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Pin compression from a rank-six original letter and an affine lower bound
on the number of pairs in its fibers. Every bound counts original letters. -/
namespace RankSixBalance
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem fiber_four (b : ℕ) : 4*b ≤ b.choose 2+10 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<4
    · interval_cases b <;> decide
    · omega

/-- A single original letter of rank c merges a pool P with 4n ≤ |P|+10c. -/
theorem kernel_pool {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      4*Fintype.card Q ≤ P.card + 10*(univ.image (fun q => M.step q a)).card ∧
      ∀ S ∈ P, (S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let f := fun q => M.step q a
  let R := univ.image f
  let B := fun i => univ.filter (fun q => f q=i)
  let C := fun i => (B i).powersetCard 2
  let P := R.biUnion C
  have dis : (R : Set Q).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    exact hij ((mem_filter.mp (hi hx)).2.symm.trans (mem_filter.mp (hj hx)).2)
  have count : (∑ i ∈ R,(B i).card)=Fintype.card Q := by
    apply Eq.trans (sum_card_fiberwise_eq_card_filter univ R f)
    have e : univ.filter (fun i => f i∈R)=univ := by ext x;simp [R]
    rw [e,card_univ]
  have pool : P.card=∑ i ∈ R,(B i).card.choose 2 := by
    change (R.biUnion C).card=_
    rw [card_biUnion dis]
    simp only [C,card_powersetCard]
  refine ⟨P,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change 4*Fintype.card Q≤P.card+10*R.card
    have h := sum_le_sum (s:=R) (fun i _ => fiber_four (B i).card)
    simpa [← Finset.mul_sum,count,Finset.sum_add_distrib,← pool,Nat.mul_comm R.card 10] using h
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2.trans
      (mem_filter.mp ((mem_powersetCard.mp hi).1 hb)).2.symm

/-- Reuse a genuine rank-five entrance when a short one has already been found. -/
theorem four_of_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ u : List α, (univ.image (fun q => M.evalFrom q u)).card≤4 ∧
      u.length≤2*v.length+Fintype.card Q-4 := by
  by_cases h : (univ.image (fun q => M.evalFrom q v)).card≤4
  · exact ⟨v,h,by omega⟩
  obtain ⟨u,rank,len⟩ := pin_image_compression M hs v (by omega)
  exact ⟨u,by omega,by omega⟩

theorem five_of_six {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) :
    ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤5 ∧
      v.length≤Fintype.card Q-3 := by
  change (univ.image (fun q => M.evalFrom q [a])).card≤6 at ha
  by_cases h : (univ.image (fun q => M.evalFrom q [a])).card≤5
  · exact ⟨[a],h,by simp;omega⟩
  obtain ⟨v,rank,len⟩ := pin_image_compression M hs [a] (by omega)
  simp only [List.length_singleton] at len
  exact ⟨v,by omega,by omega⟩

theorem finish_from_five {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤8*v.length+7*Fintype.card Q-24 +
          ((Fintype.card Q).choose 2-(4*Fintype.card Q-60))+1 := by
  obtain ⟨u,hu,ul⟩ := four_of_five M hs hn v hv
  obtain ⟨P,hP,sz,fast⟩ := kernel_pool M a
  obtain ⟨w,hw,len⟩ := pair_pool_reset M hs (by omega) u hu P 1 hP
    (fun S h => ⟨[a],by simp,fast S h⟩)
  exact ⟨w,hw,by omega⟩

theorem coarse {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (ha : (univ.image (fun q => M.step q a)).card≤6) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q).choose 2+11*Fintype.card Q+13 := by
  obtain ⟨v,hv,vl⟩ := five_of_six M hs hn a ha
  obtain ⟨w,hw,len⟩ := finish_from_five M hs hn a ha v hv
  have enough : 4*Fintype.card Q-60≤(Fintype.card Q).choose 2 := by
    obtain ⟨P,sub,sz,_⟩ := kernel_pool M a
    have ub := card_le_card sub
    rw [card_powersetCard,card_univ] at ub
    omega
  exact ⟨w,hw,by omega⟩

theorem square {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (ha : (univ.image (fun q => M.step q a)).card≤6)
    (hn : 26≤Fintype.card Q) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,len⟩ := coarse M hs (by omega) a ha
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj] at len ⊢
  have sub : 26+j-1=j+25 := by omega
  rw [Nat.choose_two_right,sub] at len
  rw [sub]
  have prod : (26+j)*(j+25)=j*j+51*j+650 := by ring
  have sq : (j+25)^2=j*j+50*j+625 := by ring
  rw [prod] at len
  rw [sq]
  exact ⟨w,hw,by omega⟩

#print axioms coarse
#print axioms square
end RankSixBalance
