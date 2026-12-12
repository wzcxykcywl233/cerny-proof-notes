import RankSplice

/-! Reduce a state threshold to a uniform assertion for the
strongly connected case of exact rank. -/
namespace LongReturns.Window54
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def cap (q n : ℕ) := if n<q then (q-1)^2-1 else (n-1)^2

theorem line (q n : ℕ) (lo : 2≤q) (ge : q≤n) :
    (q-1)^2+2*(q-1)*(n-q)≤cap q n := by
  rw [cap,if_neg (not_lt.mpr ge)]
  have e : n-1=q-1+(n-q) := by omega
  rw [e]
  nlinarith

theorem liftRank (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r q F : ℕ)
    (rank : (univ.image (fun x => M.step x a)).card≤r) (ge : q≤Fintype.card Q)
    (lo : 2≤q) (rf : r≤F) (fq : F+2≤q) (tiny : 2^(r-2)+1≤(F-r)*q)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=r →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → r≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤cap q (Fintype.card I))
    (small : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card≤r-1 → r-1≤Fintype.card I →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤F*Fintype.card I) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  let n:=Fintype.card Q
  have gn : q≤n := ge
  have bound : F*n≤(n-1)^2 := by
    have u:=Nat.mul_le_mul_right n (show F≤n-2 by omega)
    obtain ⟨b,eq⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw [eq,show 2+b-2=b by omega] at u
    rw [eq,show 2+b-1=b+1 by omega]
    nlinarith
  refine RankSplice.assemble M hs a r n rfl rank (cap q) (fun m => F*m) _ hard small
    (by simp [cap,not_lt.mpr gn,n]) bound ?_ ?_ ?_
  · intro m lt _
    unfold cap
    split
    · have top:=Nat.pow_le_pow_left (show q-1≤n-1 by omega) 2
      have one:=Nat.pow_le_pow_left (show 1≤q-1 by omega) 2
      change _≤(n-1)^2
      omega
    · exact Nat.pow_lt_pow_left (show m-1<n-1 by omega) (by decide : 2≠0)
  · intro m lt _
    have ne : r≠F := by
      intro eq
      rw [eq,Nat.sub_self,zero_mul] at tiny
      exact Nat.not_succ_le_zero _ tiny
    have h:=Nat.mul_le_mul_right (n-m) (show r+1≤F by omega)
    have eq : F*n=F*m+F*(n-m) := by rw [←Nat.mul_add,Nat.add_sub_of_le lt.le]
    rw [Nat.add_mul,one_mul] at h
    change _≤(n-1)^2
    omega
  · have h:=tiny.trans (Nat.mul_le_mul_left (F-r) gn)
    have z:=Nat.add_le_add_right h (r*n)
    rw [←Nat.add_mul,Nat.sub_add_cancel rf] at z
    exact z.trans bound
#print axioms liftRank
end LongReturns.Window54

