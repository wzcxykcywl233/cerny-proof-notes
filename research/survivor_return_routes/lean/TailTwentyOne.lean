import ExactSixTail
namespace TailTwentyOne
open Finset SixReturnMotion ExactSixTail
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem thirty (b : I → ℕ) (total : ∑ i,b i=21) :
    27≤∑ i,(b i).choose 2 := by
  have all := sum_le_sum (s:=(univ : Finset I)) (fun i _ => three_affine (b i))
  simp [← Finset.mul_sum,total,Finset.sum_add_distrib] at all
  omega

theorem thirty_eight (b : I → ℕ) (total : ∑ i,b i=21) (x y : I) (ne : x≠y)
    (hx : 6≤b x) (hy : 6≤b y) : 36≤∑ i,(b i).choose 2 := by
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

theorem from_two {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (P : Finset (Finset Q)) (sub : P⊆univ.powersetCard 2)
    (cheap : ∀ S ∈ P,(S.image (fun q => M.evalFrom q [a])).card≤1) (u : List α)
    (two : (univ.image (fun q => M.evalFrom q u)).card≤2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤u.length+((Fintype.card Q).choose 2-P.card)+1 := by
  classical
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
  let S := univ.image (fun q => M.evalFrom q u)
  by_cases one : S.card≤1
  · exact ⟨u,sync_of_one M one,by omega⟩
  have eq : S.card=2 := by change S.card≤2 at two;omega
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp eq
  obtain ⟨t,heq,ht⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.pair_bound M hs a E covers x y
  refine ⟨u++t,⟨M.evalFrom x t,?_⟩,by rw [List.length_append];omega⟩
  intro q
  have hq : M.evalFrom q u ∈ S := mem_image.mpr ⟨q,mem_univ _,rfl⟩
  rw [xy] at hq
  rw [DFA.evalFrom_of_append]
  rcases mem_insert.mp hq with h|h
  · rw [h]
  · rw [mem_singleton.mp h];exact heq.symm

#print axioms from_two
end TailTwentyOne
