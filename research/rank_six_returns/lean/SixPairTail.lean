import RankSixBalance

/-! Complete a genuine rank-three prefix with one Pin sandwich and the
physical one-letter kernel pool. -/
namespace SixPairTail
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem finish {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 6≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤6) (u : List α)
    (three : (univ.image (fun q => M.evalFrom q u)).card≤3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length≤2*u.length+Fintype.card Q-2+((Fintype.card Q).choose 2-(4*Fintype.card Q-60))+1 := by
  classical
  obtain ⟨v,two,len⟩ : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card≤2 ∧
      v.length≤2*u.length+Fintype.card Q-2 := by
    by_cases small : (univ.image (fun q => M.evalFrom q u)).card≤2
    · exact ⟨u,small,by omega⟩
    obtain ⟨v,l,vl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v,by omega,by omega⟩
  obtain ⟨P,sub,sz,cheap⟩ := RankSixBalance.kernel_pool M a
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
  have cap : E.card≤(Fintype.card Q).choose 2-(4*Fintype.card Q-60) := by
    dsimp only [E]
    rw [card_sdiff_of_subset sub,card_powersetCard,card_univ]
    omega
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

#print axioms finish
end SixPairTail
