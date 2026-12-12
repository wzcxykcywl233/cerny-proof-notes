import FullThree
import EarlyGraph

/-! Every proper terminal component of a thirteen-state table can be reset
with enough room for the entrance from the transient states. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive
variable {α Q : Type*} [Fintype Q]
/-- In the presence of an isolated label, a hard triple must contain it once.
A single affine constraint replaces the three-way coloring. -/
theorem anyBudget (M : DFA α Q) (hs : M.IsSynchronizing) (n : 3≤Fintype.card Q) (B : ℕ) (a : α)
    (e : Fin 6 → Q) (c : Q → Fin 6) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q)) (four : PairIn M 4 B) : PairIn M 3 (B+Fintype.card Q) := by
  classical
  by_cases alive : ∀ x : Fin 6,∃ y : Fin 6,x≠y ∧ Cheap M B (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := three t ti
    exact ⟨i,j,ne,w,by simp only [List.length_singleton] at wl;omega,h⟩
  push Not at alive
  obtain ⟨x,no⟩ := alive
  let f (q : Q) : ℚ := if c q=x then 2 else -1
  intro t _
  obtain ⟨w,wl,bad⟩ := breakCount M hs f t (by intro q;unfold f;split <;> norm_num)
  let r (i : Fin 3) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin 3) (ne : i≠j) (ed : Cheap M B (e (r i)) (e (r j))) : False := by
    obtain ⟨z,zl,eq⟩ := ed
    apply fail
    refine ⟨i,j,ne,(w++[a])++z,by simp;omega,?_⟩
    simp [DFA.evalFrom_of_append,entry];exact eq
  have inj : Function.Injective r := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  by_cases someX : ∃ i,r i=x
  · obtain ⟨i,hi⟩ := someX
    have form (j : Fin 3) : f (M.evalFrom (t j) w) = if j=i then 2 else -1 := by
      change (if r j=x then (2:ℚ) else -1)=_
      simp only [←hi,inj.eq_iff]
    apply bad
    simp only [form]
    exact (by decide +kernel : ∀ i : Fin 3,(∑ j : Fin 3, if j=i then (2:ℚ) else -1)=0) i
  push Not at someX
  let g : Fin 4 → Fin 6 := Fin.cases (motive:=fun _ : Fin 4 => Fin 6) x r
  have gi : Function.Injective g := by
    intro i j
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ l => exact fun h => (someX l h.symm).elim
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h => (someX k h).elim
      | succ l => exact fun h => congrArg Fin.succ (inj h)
  obtain ⟨i,j,ne,ed⟩ := four (e ∘ g) (ei.comp gi)
  have none (i j : Fin 4) (ij : i≠j) (p : Cheap M B (e (g i)) (e (g j))) : False := by
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h _ => h rfl
      | succ l => exact fun _ h => no (r l) (someX l).symm h
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ h => no (r k) (someX k).symm h.symm
      | succ l => exact fun h => hard k l (fun eq => h (congrArg Fin.succ eq))
  exact none i j ne ed


end LongReturns.EarlyThirteen

namespace LongReturns.CoreThirteen
open Finset SixReturnMotion PoolBalls ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
set_option maxHeartbeats 1500000 in
theorem terminal (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q≤12) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤143 := by
  classical
  have ge : 6≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩

  by_cases good : ∀ v : List α,v.length≤3 → Function.Injective (row M e c v)
  swap
  · push Not at good
    obtain ⟨v,vl,bad⟩ := good
    let t := a::(v++[a])
    have tl : t.length≤5 := by simp [t];omega
    have hit := ThirteenOdd.five_image M a e c entry v bad
    obtain ⟨five,four,_⟩ := SixPrice.costs M hs a rank t hit
    have three := EarlyThirteen.anyBudget M hs (by omega) _ a e c ei entry four
    obtain ⟨u,ul,ru⟩ := drop M 5 _ five _ hit
    have rz : (univ.image (fun q => M.evalFrom q (t++u))).card≤4 := by
      simpa [t,image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
    obtain ⟨w,hw,b⟩ := SixPrice.finish M hs (by omega) (t++u) rz _ _ four three
    rw [List.length_append] at b
    exact ⟨w,hw,by omega⟩
  obtain ⟨p,pl,loss⟩ := short_fiber_collision M hs c onto e (by decide)
  have len : p.length≤7 := by simp [I] at pl;omega
  by_cases f3 : ThirteenOdd.Full M e c 3
  · obtain ⟨w,hw,b⟩ := FourMoves.route M hs a e c entry _ rfl ge 3 3 le_rfl
      (ThirteenOdd.chainSelf M e c 3 f3) f3 p loss 16 (by decide)
      (fun price move maxP _ => FourMoves.escapeFour move price 4 maxP)
    exact ⟨w,hw,by omega⟩
  by_cases perm : ∀ v : List α,v.length≤4 → Function.Injective (row M e c v)
  · have f4 := full_orbit M reach a e c ei entry 4 (by omega) perm
    have chain := TwoPoolInheritance.inherit M reach e c ei onto 1 3 4 (by decide)
      (by decide) (by omega) perm f3
    obtain ⟨w,hw,b⟩ := OddRoute.bound M hs a e c entry _ rfl ge 1 4 (by decide) chain f4 p loss
    exact ⟨w,hw,by omega⟩
  push Not at perm
  obtain ⟨v,vl,bad⟩ := perm
  have branch := SparseGate.boundary M reach e c ei onto [a] entry 1 3 3 (by decide) (by decide)
    (by simp only [Fintype.card_fin];omega) (by simp only [Fintype.card_fin];omega)
    (by simp only [Fintype.card_fin];omega) good f3 v vl bad
  have cut : BoundaryOutput.Result M 1 6 2 5 (Fintype.card Q-5+1) := by simpa [I] using branch
  rcases cut with ⟨z,rz,zl⟩|⟨w,hw,one|two⟩
  · let t := a::(v++[a])
    have tl : t.length≤6 := by simp [t];omega
    obtain ⟨_,four,_⟩ := SixPrice.costs M hs a rank t (ThirteenOdd.five_image M a e c entry v bad)
    have three := EarlyThirteen.anyBudget M hs (by omega) _ a e c ei entry four
    obtain ⟨w,hw,b⟩ := SixPrice.finish M hs (by omega) z (by omega) _ _ four three
    exact ⟨w,hw,by omega⟩
  · exact ⟨w,hw,one.trans (by interval_cases h : Fintype.card Q <;> decide)⟩
  · exact ⟨w,hw,two.trans (by decide)⟩

#print axioms terminal
end LongReturns.CoreThirteen

namespace RankSixThirteen
open Finset LongReturns
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem assemble {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card≤6) (lower : 13≤Fintype.card Q)
    (hard : Fintype.card Q=13 → (univ.image (fun q => M.step q a)).card=6 →
      (∀ x y,∃ w : List α,M.evalFrom x w=y) → ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases high : 14≤Fintype.card Q
  · exact _root_.RankSixFromFourteen.square M hs a rank high
  have n : Fintype.card Q=13 := by omega
  have easy : 11*Fintype.card Q+1≤(Fintype.card Q-1)^2 := by norm_num [n]
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases six : (univ.image (fun q => M.step q a)).card=6
    · exact by rw [n];exact hard n six connected
    obtain ⟨w,hw,b⟩ := five_word_cost M hs (by omega) [a] (by change (univ.image (fun q => M.step q a)).card≤5;omega)
    simp only [List.length_singleton] at b
    exact ⟨w,hw,by omega⟩
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply connected
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun q => M.step q a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro q h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤6 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases six : U.card=6
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [count,six];exact rank)
    have enter (q : Q) : M.step q a∈D := by
      have mem : M.step q a∈F := mem_image_of_mem _ (mem_univ q)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length+1≤(Fintype.card Q-1)^2 := by
      obtain ⟨w,hw,b⟩ := CoreThirteen.terminal R syncD a six (by omega) reachD
      exact ⟨w,hw,by norm_num [n];omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun q => ?_⟩,by simpa using b⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step q a,enter q⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧ 1+6*(Fintype.card Q-D.card)+w.length≤(Fintype.card Q-1)^2 := by
    by_cases ge : 5≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := five_word_cost R syncD ge [a] (by change U.card≤5;omega)
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤16 := (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤4 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 6 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩


#print axioms assemble
end RankSixThirteen
