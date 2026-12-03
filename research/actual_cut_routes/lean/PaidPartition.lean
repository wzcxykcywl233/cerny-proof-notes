import PaidBlockWalk

/-! Canonical paid partitions on the physical labels. A plateau in their
number gives invariance under any collection of real cheap permutations. -/
namespace PaidPartition
open Finset SaturatedRows CoarsePaid PaidBlockWalk
variable {A I Q : Type*} [Fintype I] [DecidableEq I]
variable (M : DFA A Q) (e : I → Q)

def roots (L : ℕ) (i k : I) := Paid M e (Set.range e) L (atom (e i)-atom (e k))
def paidRel (L : ℕ) (i k : I) := roots M e L i k ∧ roots M e L k i

def partition (L : ℕ) : Setoid I where
  r:=paidRel M e L
  iseqv:=by
    refine ⟨?_,?_,?_⟩
    · intro i;constructor <;> simp [roots,Paid.zero]
    · intro i k h;exact ⟨h.2,h.1⟩
    · intro i j k p q
      exact ⟨by simpa only [roots,sub_add_sub_cancel] using Paid.add p.1 q.1,
        by simpa only [roots,sub_add_sub_cancel] using Paid.add q.2 p.2⟩

abbrev Class (L : ℕ):= Quotient (partition M e L)
def label (L : ℕ) (i : I) : Class M e L := Quotient.mk _ i
noncomputable def count (L : ℕ):= Nat.card (Class M e L)

theorem expandBudget {L U : ℕ} (le : L≤U) {i j : I} (old : paidRel M e L i j) : paidRel M e U i j :=
  ⟨CoarsePaid.mono old.1 le,CoarsePaid.mono old.2 le⟩

def proj {L U : ℕ} (le : L≤U) : Class M e L → Class M e U :=
  Quotient.lift (label M e U) (fun _ _ rel => Quotient.sound (expandBudget M e le rel))

theorem surj {L U : ℕ} (le : L≤U) : Function.Surjective (proj M e le) := by
  intro b
  obtain ⟨i,rfl⟩:=Quotient.mk_surjective b
  exact ⟨Quotient.mk _ i,rfl⟩

theorem monoton {L U : ℕ} (le : L≤U) : count M e U ≤ count M e L :=
  Nat.card_le_card_of_surjective _ (surj M e le)

theorem back {L U : ℕ} (le : L≤U) (plateau : count M e U=count M e L) {i j : I}
    (next : paidRel M e U i j) : paidRel M e L i j := by
  classical
  let _ : Fintype (Class M e L):=Fintype.ofFinite _
  let _ : Fintype (Class M e U):=Fintype.ofFinite _
  have eq : Fintype.card (Class M e L)=Fintype.card (Class M e U) := by
    simpa [count,Nat.card_eq_fintype_card] using plateau.symm
  have one : Function.Injective (proj M e le) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj M e le,eq⟩ |>.injective
  have same : proj M e le (label M e L i)=proj M e le (label M e L j):=Quotient.sound next
  exact Quotient.exact (one same)

theorem translated {L A0 : ℕ} {i k : I} (old : paidRel M e L i k) (z : List A)
    (cheap : z.length≤A0) (g : I → I) (perm : Function.Injective g)
    (real : ∀b,M.evalFrom (e b) z=e (g b)) : paidRel M e (L+A0) (g i) (g k) := by
  classical
  let S : Finset I:={i,k}
  have same : clique M e L S := by
    intro p hp q hq
    have pp : p=i ∨ p=k := by simpa [S] using hp
    have qq : q=i ∨ q=k := by simpa [S] using hq
    rcases pp with rfl | rfl <;> rcases qq with rfl | rfl
    · simpa using (Paid.zero : Paid M e (Set.range e) L 0)
    · exact old.1
    · exact old.2
    · simpa using (Paid.zero : Paid M e (Set.range e) L 0)
  have nxt:=transportClique M e same z g perm real
  have a : g i∈S.image g:=mem_image_of_mem g (by simp [S])
  have b : g k∈S.image g:=mem_image_of_mem g (by simp [S])
  exact expandBudget M e (Nat.add_le_add_left cheap L) ⟨nxt _ a _ b,nxt _ b _ a⟩

theorem closes [Nonempty I] {G : Type*} (g : G → I → I) (words : G → List A) (L A0 : ℕ)
    (cheap : ∀a,(words a).length≤A0) (perms : ∀a,Function.Injective (g a))
    (real : ∀a i,M.evalFrom (e i) (words a)=e (g a i)) :
    ∃ n ≤ count M e L-1,∀a i k,paidRel M e (L+n*A0) i k →
      paidRel M e (L+n*A0) (g a i) (g a k) := by
  classical
  let c (n : ℕ):=count M e (L+n*A0)
  have pos (n : ℕ) : 0<c n:=by
    let recType:=Class M e (L+n*A0)
    have _ : Nonempty recType:=⟨label M e (L+n*A0) (Classical.choice (inferInstance : Nonempty I))⟩
    exact Nat.card_pos (α:=recType)
  have succ (n : ℕ) : c (n+1) ≤ c n :=
    monoton M e (show L+n*A0≤L+(n+1)*A0 by rw [Nat.add_one_mul];omega)
  have flat : ∃n<c 0,c (n+1)=c n := by
    by_contra! never
    have falling (n : ℕ) (hn : n≤c 0) : c n+n≤c 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have p:=ih (by omega);have q:=succ n;have r:=never n (by omega);omega
    have bad:=falling (c 0) le_rfl;have good:=pos (c 0);omega
  obtain ⟨n,small,eq⟩:=flat
  have sz : c 0=count M e L:=by simp [c]
  refine ⟨n,by omega,?_⟩
  intro a i k h
  have paid:=translated M e h (words a) (cheap a) (g a) (perms a) (real a)
  have base : L+n*A0+A0=L+(n+1)*A0:=by rw [Nat.add_one_mul];omega
  rw [base] at paid
  exact back M e (by rw [Nat.add_one_mul];omega) eq paid

#print axioms closes
end PaidPartition
