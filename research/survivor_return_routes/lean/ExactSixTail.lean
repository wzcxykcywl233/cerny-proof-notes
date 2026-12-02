import PoolBalls
import SixPairTail

/-! Exact accounting for all pairs in six labelled fibers, including
the extra gain of two physical fibers of size at least six. -/
namespace ExactSixTail
open Finset PoolBalls SixReturnMotion
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem three_affine (b : ℕ) : 3*b≤b.choose 2+6 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<3
    · interval_cases b <;> decide
    · omega

theorem two_affine (b : ℕ) : 2*b≤b.choose 2+3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b.succ.choose 2=b.choose 1+b.choose 2 from Nat.choose_succ_succ b 1,Nat.choose_one_right]
    by_cases small : b<2
    · interval_cases b <;> decide
    · omega

theorem large_affine (b : ℕ) (h : 6≤b) : 2*b+3≤b.choose 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 6+(t+1)=(6+t)+1 from by omega,Nat.choose_succ_succ (6+t) 1,Nat.choose_one_right]
    change 2*(6+t+1)+3≤6+t+(6+t).choose 2
    have c := ih (by omega)
    omega

theorem exact_kernel {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α)
    (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q)) :
    ∃ P : Finset (Finset Q), P⊆univ.powersetCard 2 ∧
      P.card=∑ i : I,((pool c {i}).card).choose 2 ∧
      (∑ i : I,(pool c {i}).card)=Fintype.card Q ∧
      ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1 := by
  classical
  let B (i : I) := pool c {i}
  let C (i : I) := (B i).powersetCard 2
  let P := univ.biUnion C
  have dis : ((univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr;intro p hp hq
    obtain ⟨hi,hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hj,_⟩ := mem_powersetCard.mp hq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.card by omega)
    have xi : c x=i := mem_singleton.mp (mem_filter.mp (hi hx)).2
    have xj : c x=j := mem_singleton.mp (mem_filter.mp (hj hx)).2
    exact hij (xi.symm.trans xj)
  refine ⟨P,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hi).2⟩
  · change (univ.biUnion C).card=_
    rw [card_biUnion (by simpa using dis)]
    simp [C,B]
  · simpa [pool] using (sum_card_fiberwise_eq_card_filter (univ : Finset Q) (univ : Finset I) c)
  · intro S hS
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hS
    apply card_le_one.mpr
    rintro x hx y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    have qi : c q=i := mem_singleton.mp (mem_filter.mp ((mem_powersetCard.mp hi).1 hq)).2
    have ti : c t=i := mem_singleton.mp (mem_filter.mp ((mem_powersetCard.mp hi).1 ht)).2
    change M.step q a=M.step t a
    rw [entry,entry,qi,ti]

theorem thirty (b : I → ℕ) (total : ∑ i,b i=22) :
    30≤∑ i,(b i).choose 2 := by
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => three_affine (b i))
  simp [← Finset.mul_sum,total,Finset.sum_add_distrib] at all
  omega

theorem thirty_eight (b : I → ℕ) (total : ∑ i,b i=22) (x y : I) (ne : x≠y)
    (hx : 6≤b x) (hy : 6≤b y) : 38≤∑ i,(b i).choose 2 := by
  classical
  let g (i : I) := if i=x then 6 else if i=y then 6 else 0
  have point (i : I) : 2*b i+g i≤(b i).choose 2+3 := by
    by_cases eq : i=x
    · subst i;have h := large_affine (b x) hx;simp [g];omega
    by_cases eq' : i=y
    · subst i;have h := large_affine (b y) hy;simp [g,ne.symm];omega
    simp [g,eq,eq',two_affine]
  have gs : ∑ i,g i=12 := by
    have repr (i : I) : g i=(if i=x then 6 else 0)+(if i=y then 6 else 0) := by
      by_cases e : i=x <;> by_cases f : i=y <;> simp_all [g]
    simp [repr,Finset.sum_add_distrib]
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => point i)
  simp [Finset.sum_add_distrib,←Finset.mul_sum,total,gs] at all
  omega

theorem finish {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (P : Finset (Finset Q)) (sub : P⊆univ.powersetCard 2)
    (cheap : ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1) (u : List α)
    (three : (univ.image (fun q => M.evalFrom q u)).card≤3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤2*u.length+Fintype.card Q-2+((Fintype.card Q).choose 2-P.card)+1 := by
  classical
  obtain ⟨v,two,len⟩ : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤2 ∧
      v.length≤2*u.length+Fintype.card Q-2 := by
    by_cases small : (univ.image (fun q => M.evalFrom q u)).card≤2
    · exact ⟨u,small,by omega⟩
    obtain ⟨v,l,vl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v,by omega,by omega⟩
  let E := univ.powersetCard 2 \ P
  have covers (x y : Q) (ne : M.step x a ≠ M.step y a) : {x,y}∈E := by
    have xy : x≠y := fun h => ne (congrArg (fun i => M.step i a) h)
    apply mem_sdiff.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy⟩,?_⟩
    intro h
    have low := cheap _ h
    apply ne
    exact card_le_one.mp low _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : x∈({x,y}:Finset Q)))
      _ (mem_image_of_mem (fun q => M.evalFrom q [a]) (by simp : y∈({x,y}:Finset Q)))
  have cap : E.card≤(Fintype.card Q).choose 2-P.card := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
  let S := univ.image (fun q => M.evalFrom q v)
  by_cases one : S.card≤1
  · exact ⟨v,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨v++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q v ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

#print axioms thirty_eight
#print axioms finish
end ExactSixTail
