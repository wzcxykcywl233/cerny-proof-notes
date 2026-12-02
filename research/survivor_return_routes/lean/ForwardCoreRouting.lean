import ForwardSurvivorBudget
import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Routing using actual words as macro letters. Strong connectivity of the one-point
graph suffices even when every internal generator is singular. -/
namespace ForwardCoreRouting
open Finset ForwardSurvivorBudget
variable {α β Q : Type*} [DecidableEq Q] (M : DFA α Q) (menu : β → List α)

def wordDFA : DFA β Q where
  step := fun q a => M.evalFrom q (menu a)
  start := M.start
  accept := M.accept

omit [DecidableEq Q] in
theorem flatten (q : Q) (w : List β) :
    (wordDFA M menu).evalFrom q w = M.evalFrom q (w.flatMap menu) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons,List.flatMap_cons,DFA.evalFrom_of_append]
    exact ih _

omit [DecidableEq Q] in
theorem preserve (S : Finset Q) (closed : ∀ a, ∀ q ∈ S, M.evalFrom q (menu a) ∈ S)
    (w : List β) (q : Q) (hq : q ∈ S) : (wordDFA M menu).evalFrom q w ∈ S := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih _ (closed a q hq)

theorem price (A : ℕ) (cost : ∀ a, (menu a).length ≤ A) (w : List β) :
    (w.flatMap menu).length ≤ w.length * A := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_one_mul]
    have := cost a
    omega

theorem route (D K : Finset Q) (A : ℕ) (cost : ∀ a, (menu a).length ≤ A)
    (dc : ∀ a, ∀ q ∈ D, M.evalFrom q (menu a) ∈ D)
    (kc : ∀ a, ∀ q ∈ K, M.evalFrom q (menu a) ∈ K)
    (conn : ∀ x ∈ D, ∀ y ∈ D, ∃ w : List β, M.evalFrom x (w.flatMap menu) = y)
    (x : Q) (hx : x ∈ D) (y : Q) (hy : y ∈ D) :
    ∃ w : List α, w.length ≤ (D.card-1)*A ∧ M.evalFrom x w=y ∧
      (∀ q ∈ D, M.evalFrom q w ∈ D) ∧ (∀ q ∈ K, M.evalFrom q w ∈ K) := by
  classical
  obtain ⟨word,hit⟩ := conn x hx y hy
  have escape : ∃ w : List β, (wordDFA M menu).evalFrom x w ∉ D.erase y := by
    refine ⟨word,?_⟩
    rw [flatten,hit]
    exact notMem_erase y D
  obtain ⟨w,out,wl⟩ :=
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_exit
      (wordDFA M menu) x (D.erase y) escape
  rw [card_erase_of_mem hy] at wl
  have xD := preserve M menu D dc w x hx
  have hit' : (wordDFA M menu).evalFrom x w = y := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,xD⟩)
  refine ⟨w.flatMap menu,(price menu A cost w).trans (Nat.mul_le_mul_right A wl),?_,?_,?_⟩
  · rwa [←flatten]
  · intro q hq; rw [←flatten]; exact preserve M menu D dc w q hq
  · intro q hq; rw [←flatten]; exact preserve M menu K kc w q hq

theorem reset_from_menu (D K : Finset Q) (dis : Disjoint D K)
    (A : ℕ) (cost : ∀ a, (menu a).length ≤ A)
    (dc : ∀ a, ∀ q ∈ D, M.evalFrom q (menu a) ∈ D)
    (kc : ∀ a, ∀ q ∈ K, M.evalFrom q (menu a) ∈ K)
    (conn : ∀ x ∈ D, ∀ y ∈ D, ∃ w : List β, M.evalFrom x (w.flatMap menu)=y)
    (u t b : List α) (entry : ∀ q, M.evalFrom q u ∈ D ∪ K)
    (send : ∀ x ∈ D, M.evalFrom x t ∈ D ∪ K)
    (z : Q) (zd : z ∈ D) (zk : M.evalFrom z t ∈ K)
    (back : ∀ x ∈ D, M.evalFrom x b ∈ D)
    (j x : Q) (xd : x ∈ D) (joint : M.evalFrom x b=j)
    (park : ∀ y ∈ K, M.evalFrom y b=j) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ u.length+b.length+((img M D b).card-1)*(2*((D.card-1)*A)+t.length+b.length) :=
  reset M D K dis _ (route M menu D K A cost dc kc conn) u t b entry send z zd zk back j x xd joint park

#print axioms reset_from_menu
end ForwardCoreRouting
