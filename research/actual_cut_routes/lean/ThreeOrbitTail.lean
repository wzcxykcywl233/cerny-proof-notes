import OrbitGateSweep

/-! At most three edge orbits on six labels cost at most twelve cheap
moves, seven possible price increments, and three singular gates. -/
namespace ThreeOrbitTail
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth OrbitPairClasses

theorem price (A : Set Perm) (C D h H : ℕ) (bound : (classes A).card≤3) (ch : C≤H) (cheapH : h≤H) :
    (∑ F∈classes A,OrbitGateSweep.charge C D h F)≤12*C+7*D+3*H := by
  have tot := OrbitPairClasses.total A
  have count : (∑ F∈classes A,(F.card-1))+(classes A).card=15 := by
    have eq (F : Family) (hf : F∈classes A) : F.card-1+1=F.card := by
      have := card_pos.mpr (OrbitPairClasses.nonempty A F hf)
      omega
    have t := sum_congr (s₁:=classes A) (s₂:=classes A) rfl eq
    simpa [sum_add_distrib,tot] using t
  have halves : (∑ F∈classes A,(F.card/2))≤7 := by
    have b := sum_le_sum (s:=classes A) (fun F _ => (show 2*(F.card/2)≤F.card by omega))
    rw [←Finset.mul_sum,tot] at b;omega
  have pay := Nat.mul_le_mul_right D halves
  simp only [OrbitGateSweep.charge,sum_add_distrib,←Finset.sum_mul,sum_const,smul_eq_mul]
  have rem : (∑ F∈classes A,(F.card-1))=15-(classes A).card := by omega
  rw [rem]
  interval_cases t : (classes A).card <;> norm_num <;> omega

theorem after_pair {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    (low : (univ.image (fun q => M.evalFrom q v)).card≤2) (B : ℕ)
    (cheapPair : ∀ R : Edge,R.card=2 → ∃ z : List α,z.length≤B ∧ (R.image (fun i => M.evalFrom (e i) z)).card≤1) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤v.length+1+B := by
  classical
  let R := univ.image (fun q => c (M.evalFrom q v))
  have eq : R=(univ.image (fun q => M.evalFrom q v)).image c := by simp [R,image_image,Function.comp_def]
  have sz : R.card≤2 := eq ▸ card_image_le.trans low
  have get : ∃ z : List α,z.length≤B ∧ (R.image (fun i => M.evalFrom (e i) z)).card≤1 := by
    by_cases one : R.card≤1
    · exact ⟨[],by simp,card_image_le.trans one⟩
    · exact cheapPair R (by omega)
  obtain ⟨z,hl,last⟩ := get
  let w := (v++[a])++z
  have eval (q : Q) : M.evalFrom q w=M.evalFrom (e (c (M.evalFrom q v))) z := by
    simp [w,DFA.evalFrom_of_append,entry]
  have inside (q : Q) : M.evalFrom q w∈R.image (fun i => M.evalFrom (e i) z) := by
    rw [eval]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ q))
  exact ⟨w,⟨M.evalFrom M.start w,fun q => card_le_one.mp last _ (inside q) _ (inside M.start)⟩,by simp [w];omega⟩

#print axioms price
end ThreeOrbitTail
