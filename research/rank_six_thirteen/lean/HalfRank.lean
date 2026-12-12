import Majority

/-! Compression through the upper half of a rank interval. -/
namespace LongReturns.LowWord
open Finset ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem upperPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (lo : 2≤r) (i : ℕ) (hi : i<r-r/2) :
    PairIn M (r-i) ((i+1)*(b.length+(Fintype.card Q-r)+i)+1) := by
  have rn : r≤Fintype.card Q := rank ▸ by simpa using
    (card_image_le (s:=univ) (f:=fun q => M.evalFrom q b))
  induction i with
  | zero =>
    obtain ⟨e,_,c,entry⟩ := label M b r rn rank.le
    have p := ChromaticFourTail.step M hs lo e b c entry id 0
      (fun i j h => by change i=j at h; subst j; exact Cheap.refl _ _ _)
    simpa [Nat.add_assoc] using p
  | succ i ih =>
    have p := ih (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at p
    have q := majority M hs b r rank (r-(i+1)) (by omega) (by omega) (by omega) _ p
    rw [show Fintype.card Q-(2*(r-(i+1))-r)=Fintype.card Q-r+2*(i+1) by omega] at q
    convert q using 1
    ring

/-- Each compression segment acts on the actual image left by the preceding one.
The reference word b is used only to price pairs, so the starting set T may be arbitrary. -/
theorem upperDrop (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (lo : 2≤r) (T : Finset Q) (size : T.card≤r) (j : ℕ) (hi : j≤r-r/2) :
    ∃ u : List α, (T.image (fun q => M.evalFrom q u)).card≤r-j ∧
      6*u.length≤6*j+j*(j+1)*(3*(b.length+(Fintype.card Q-r))+2*(j-1)) := by
  induction j with
  | zero => exact ⟨[],by simpa using size,by simp⟩
  | succ j ih =>
    obtain ⟨v,small,vl⟩ := ih (by omega)
    have p := upperPair M hs b r rank lo j (by omega)
    obtain ⟨u,ul,ur⟩ := drop M _ _ p _ small
    refine ⟨v++u,?_,?_⟩
    · simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append,Nat.sub_sub] using ur
    · rw [List.length_append]
      let B := b.length+(Fintype.card Q-r)
      have toll : (6*j+j*(j+1)*(3*B+2*(j-1))) + 6*((j+1)*(B+j)+1) =
          6*(j+1)+(j+1)*(j+1+1)*(3*B+2*(j+1-1)) := by
        cases j <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring
      unfold B at toll
      omega

theorem halfRank (M : DFA α Q) (hs : M.IsSynchronizing)
    (b : List α) (r : ℕ) (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (lo : 2≤r) :
    let m := r-r/2
    ∃ w : List α, (univ.image (fun q => M.evalFrom q w)).card≤r/2 ∧
      w.length≤b.length+(m*(m+1)/2)*(b.length+Fintype.card Q) := by
  let m := r-r/2
  have rn : r≤Fintype.card Q := rank ▸ by simpa using
    (card_image_le (s:=univ) (f:=fun q => M.evalFrom q b))
  obtain ⟨u,ur,ul⟩ := upperDrop M hs b r rank lo _ rank.le m le_rfl
  refine ⟨b++u,?_,?_⟩
  · rw [show r-m=r/2 by omega] at ur
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using ur
  · rw [List.length_append]
    change b.length+u.length ≤ b.length+(m*(m+1)/2)*(b.length+Fintype.card Q)
    have a : 6*m ≤ m*(m+1)*3 := by
      have h := Nat.mul_le_mul_left m (show 2 ≤ m+1 by omega)
      omega
    have bnd := Nat.mul_le_mul_left (m*(m+1))
      (show 3+ (3*(b.length+(Fintype.card Q-r))+2*(m-1)) ≤ 3*(b.length+Fintype.card Q) by omega)
    rw [Nat.mul_add,←Nat.mul_assoc _ 3 (b.length+Fintype.card Q)] at bnd
    obtain ⟨p,hp⟩ := Nat.even_mul_succ_self m
    have eq : m*(m+1)*3*(b.length+Fintype.card Q)=6*((m*(m+1)/2)*(b.length+Fintype.card Q)) := by
      rw [show m*(m+1)/2=p by omega,hp]
      ring
    omega

#print axioms upperPair
#print axioms upperDrop
#print axioms halfRank
end LongReturns.LowWord
