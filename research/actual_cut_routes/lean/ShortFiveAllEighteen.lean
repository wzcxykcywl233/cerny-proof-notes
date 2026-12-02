import SixEighteenBridge

/-! Retain the initial rank-five word through terminal restriction. When its
terminal image still has five states, every original survivor is already a
terminal survivor after exactly that same word. -/
namespace ShortFiveAllEighteen
open Finset CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem reset {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (rules : ∀ (D : Finset Q) (d : D) (cl : ∀ q∈D,∀ a,M.step q a∈D),
       FiveCheapBridge.Rule (restricted M D d cl))
    (hs : M.IsSynchronizing) (n : Fintype.card Q=18) (v : List α) (vl : v.length≤9)
    (rank : (univ.image (fun q => M.evalFrom q v)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤289 := by
  classical
  obtain ⟨D,d,cl,syncD,reachD⟩ := exists_terminal M hs
  let R := restricted M D d cl
  let F := univ.image (fun q => M.evalFrom q v)
  let U := univ.image (fun q : D => R.evalFrom q v)
  have size : Fintype.card D=D.card := Fintype.card_coe _
  have dim : Fintype.card D≤18 := size ▸ (D.card_le_univ.trans_eq n)
  have sub : U.image Subtype.val⊆F := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z.val,mem_univ _,(restricted_eval M D d cl v z).symm⟩
  have cnt : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have five : U.card≤5 := cnt ▸ (card_le_card sub).trans rank
  by_cases low : U.card≤4
  · have get : ∃ s : List α,R.IsSynchronizingWord s ∧ v.length+5*(Fintype.card Q-D.card)+s.length≤289 := by
      by_cases enough : 5≤Fintype.card D
      · obtain ⟨s,hw,sl⟩ := pair_pool_reset R syncD enough v low ∅ 0 (empty_subset _) (by simp)
        have cap := Nat.choose_le_choose 2 dim
        rw [size] at cap sl
        norm_num [Nat.choose] at cap
        simp only [card_empty,Nat.sub_zero,Nat.add_zero] at sl
        exact ⟨s,hw,by omega⟩
      · obtain ⟨s,hw,sl⟩ := CernyTerminalBudgets.small_power R syncD
        have cap : 2^(Fintype.card D)≤16 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤4 by omega)).trans (by decide)
        exact ⟨s,hw,by omega⟩
    obtain ⟨s,hw,b⟩ := get
    obtain ⟨z,_,_,result,len⟩ := splice_restricted M D d cl hs v 5 rank s hw
    exact ⟨v++z++s,result,len.trans b⟩
  have fsmall : F.card≤5 := rank
  have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [cnt];change F.card≤_;omega)
  have same (x : Q) : ∃ y : D,M.evalFrom x v=M.evalFrom y.val v := by
    have hx : M.evalFrom x v∈F := mem_image_of_mem _ (mem_univ x)
    rw [←eq] at hx
    obtain ⟨z,hz,matchx⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact ⟨y,matchx.symm.trans (restricted_eval M D d cl v y)⟩
  obtain rank4|done := FiveCheapBridge.splitPrefix R (rules D d cl) syncD reachD v five 7 (by omega) 3 (by decide) (by omega)
  · obtain ⟨u,ur,ul⟩ := rank4
    let Y := univ.image (fun q : D => R.evalFrom q (v++u))
    have use : univ.image (fun q => M.evalFrom q (v++u))⊆Y.image Subtype.val := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨y,yy⟩ := same q
      refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ y),?_⟩
      rw [restricted_eval,DFA.evalFrom_of_append,DFA.evalFrom_of_append,yy]
    have four : (univ.image (fun q => M.evalFrom q (v++u))).card≤4 :=
      (card_le_card use).trans (card_image_le.trans ur)
    let K : DFA Unit Q := {start:=M.start,accept:=Set.univ,step:=fun q _ => M.evalFrom q v}
    obtain ⟨P,sp,pop,quick⟩ := RankSixBalance.kernel_pool K ()
    change 4*Fintype.card Q≤P.card+10*(univ.image (fun q => M.evalFrom q v)).card at pop
    obtain ⟨w,hw,b⟩ := pair_pool_reset M hs (by omega) (v++u) four P v.length sp
      (fun T h => ⟨v,le_rfl,quick T h⟩)
    norm_num [n,Nat.choose] at b
    simp only [List.length_append] at ul
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,⟨y,hy⟩,b⟩ := done
    refine ⟨v++w,⟨y.val,fun x => ?_⟩,by omega⟩
    obtain ⟨q,matchq⟩ := same x
    rw [DFA.evalFrom_of_append,matchq,←DFA.evalFrom_of_append,←restricted_eval M D d cl (v++w) q]
    exact congrArg Subtype.val (hy q)

#print axioms reset
end ShortFiveAllEighteen
