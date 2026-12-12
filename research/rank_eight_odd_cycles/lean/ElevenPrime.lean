import PrimeOdd
import EightLate

/-! A transitive permutation action on the eleven labels provides a direct
pair price. Both the actual prefix and the last pair use the same radii. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advancePrime (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

omit [Fintype Q] [DecidableEq Q] in
theorem primeFinal (M : DFA α Q)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (k : ℕ) (small : k<v.length)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) :
    PairIn M 2 (50*(k+1)+5*(v.length+1)+1) := by
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  intro f _
  refine ⟨0,1,by decide,?_⟩
  obtain ⟨w,wl,eq⟩:=PrimeGate.pairOdd (I:=Fin 11) (by norm_num) (by decide) M e
    (action M e c k) fee (k+1) (v.length+1) (by omega)
    (fun g => Nat.add_le_add_right g.property 1) (fun g => perm g.val g.property)
    all (realize M a e c entry k) _ (by simp) _ gate bad (c (f 0)) (c (f 1))
  rw [Fintype.card_fin,show Nat.choose 11 2=55 by decide,show 55/11=5 by decide] at wl
  refine ⟨a::w,by simp only [List.length_cons];omega,?_⟩
  change M.evalFrom (M.step (f 0) a) w=M.evalFrom (M.step (f 1) a) w
  rwa [entry,entry]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem elevenPrimeLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+478≤91*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,rz⟩,p8⟩ := bounds M hs a 11 (by decide) e c entry onto l k lk good tr two v bad
  have p2 := primeFinal M a e c entry v bad k small good tr
  let x := a::(v++[a])
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := by
    let X := univ.image (ret M e c v)
    have low : X.card≤10 := by
      have up := X.card_le_univ
      by_contra! fail
      have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
        change X.card=_
        rw [card_univ,Fintype.card_fin]
        rw [Fintype.card_fin] at up
        omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q x) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show x=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z7,l7,r7⟩ := advancePrime M 8 _ p8 z rz
  have p7 := reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide) (by decide) (by decide) r11 _ p8
  obtain ⟨z6,l6,r6⟩ := advancePrime M 7 _ p7 z7 r7
  have p6 := reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide) (by decide) (by decide) r11 _ p7
  obtain ⟨z5,l5,r5⟩ := advancePrime M 6 _ p6 z6 r6
  have p5 := reuse M hs x 5 10 1 (by decide) (by omega) (by decide) (by decide) (by decide) rx _ p6
  obtain ⟨z4,l4,r4⟩ := advancePrime M 5 _ p5 z5 r5
  have p4 := reuse M hs z 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rz _ p5
  obtain ⟨z3,l3,r3⟩ := advancePrime M 4 _ p4 z4 r4
  have p3 := reuse M hs z6 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨z2,l2,r2⟩ := advancePrime M 3 _ p3 z3 r3
  obtain ⟨w,wl,hw⟩ := advancePrime M 2 _ p2 z2 r2
  simp only [List.length_singleton] at l6 l5 l4 l3 l2 wl
  have price : w.length+32≤28*v.length+54*(k+1)+4*(l+1)+12*toll (k+1) (l+1)+24*Fintype.card Q := by omega
  unfold toll at price
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms primeFinal
#print axioms elevenPrimeLinear
end LongReturns.OrbitWindow
