import TripleCutBalance

/-! A transitive menu of price P escapes a forbidden pair using at most
one move of price P and one move of price C if its C-menu has at most one
common fixed point. -/
namespace SingleHoleExit
open Finset SixReturnMotion WeightedBallGrowth

def Fixed {A : Set Perm} (short : A → Prop) (i : I) :=
  ∀ a,short a → (action A).step i a=i

def Escapes {A : Set Perm} (p : A → ℕ) (L : ℕ) :=
  ∀ (i : I) (F : Finset I),F.card=2 → ∃ w : List A,cost p w≤L ∧ (action A).evalFrom i w∉F

theorem of_growth {A : Set Perm} (p : A → ℕ) (B : ℕ)
    (two : Growth (action A) p B 2) : Escapes p B := by
  intro i F ff
  by_contra! all
  have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at ff;omega
  have growth := two {i} F (by simp) proper (by
    intro x hx w wl;have hxi : x=i := by simpa using hx
    exact hxi ▸ all w wl)
  rw [card_singleton,ff] at growth;omega

theorem of_fixed {A : Set Perm} (p : A → ℕ) (short : A → Prop) (C P : ℕ)
    (cp : ∀ a,short a → p a≤C) (fp : ∀ a,p a≤P)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (unique : ∀ i j,Fixed short i → Fixed short j → i=j) : Escapes p (P+C) := by
  classical
  intro i F card
  by_cases inside : i∈F
  swap
  · exact ⟨[],by simp,inside⟩
  have proper : F≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at card;omega
  have form (j : I) (ne : i≠j) (hj : j∈F) : F={i,j} := by
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,inside,hj] : ({i,j}:Finset I)⊆F)
      (by rw [card_pair ne,card])).symm
  by_cases fixed : Fixed short i
  · have ip : ({i}:Finset I)≠univ := by
      intro eq;have hh := congrArg Finset.card eq;simp at hh
    obtain ⟨x,hx,b,mov⟩ := full_can_leave (action A) reach {i} (singleton_nonempty _) ip
    have xi : x=i := mem_singleton.mp hx
    subst x
    let j := (action A).step i b
    have ne : j≠i := fun h => mov (mem_singleton.mpr h)
    by_cases hj : j∈F
    swap
    · exact ⟨[b],by simp;have := fp b;omega,hj⟩
    have jfree : ¬Fixed short j := fun h => ne (unique j i h fixed)
    unfold Fixed at jfree
    push Not at jfree
    obtain ⟨a,cheap,out⟩ := jfree
    have far : (action A).step j a≠i := by
      intro h
      have same : a.val j=a.val i := h.trans (fixed a cheap).symm
      exact ne (a.val.injective same)
    refine ⟨[b,a],by simp;have := cp a cheap;have := fp b;omega,?_⟩
    change (action A).step j a∉F
    rw [form j ne.symm hj]
    simp [far,out]
  · unfold Fixed at fixed
    push Not at fixed
    obtain ⟨b,cheap,mov⟩ := fixed
    let j := (action A).step i b
    have ne : j≠i := mov
    by_cases hj : j∈F
    swap
    · exact ⟨[b],by simp;have := cp b cheap;omega,hj⟩
    obtain ⟨x,hx,a,out⟩ := full_can_leave (action A) reach F ⟨i,inside⟩ proper
    have h : x=i ∨ x=j := by simpa [form j ne.symm hj] using hx
    rcases h with rfl|rfl
    · exact ⟨[a],by simp;have := fp a;omega,out⟩
    · exact ⟨[b,a],by simp;have := cp b cheap;have := fp a;omega,out⟩

#print axioms of_fixed
end SingleHoleExit
