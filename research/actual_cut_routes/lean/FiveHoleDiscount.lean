import FivePointReturns

/-! A nonidentity cheap permutation discounts every four-edge point route on five labels. -/
namespace FiveHoleDiscount
open Finset

private theorem fixNext (g : Equiv.Perm (Fin 5)) {S T : Finset (Fin 5)}
    (sub : S  ⊆  T) (size : T.card = S.card+1) (fixed : ∀ i ∈ S, g i=i)
    (stable : ∀ i ∈ T, g i ∈ T) : ∀ i ∈ T, g i=i := by
  classical
  have cs : (T \ S).card=1 := by rw [card_sdiff_of_subset sub,size]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp cs
  intro i hi
  by_cases inside : i ∈ S
  · exact fixed i inside
  have gi : g i ∉ S := by
    intro h
    have same := g.injective (fixed (g i) h)
    exact inside (same ▸ h)
  have h1 := mem_sdiff.mpr ⟨hi,inside⟩
  have h2 := mem_sdiff.mpr ⟨stable i hi,gi⟩
  rw [ha,mem_singleton] at h1 h2
  exact h2.trans h1.symm

theorem hole {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (A : Equiv.Perm (Fin 5) → Prop) (cross : FiveFamilyCover.Crosses A)
    (P C : ℕ) (le : C ≤ P)
    (raw : ∀ g,A g → ∃ u : List α,u.length ≤ P ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (g : Equiv.Perm (Fin 5)) (ng : g≠1)
    (cheap : ∃ u : List α,u.length ≤ C ∧ ∀ i,M.evalFrom (e i) u=e (g i))
    (x y : Fin 5) :
    ∃ (w : List α) (π : Equiv.Perm (Fin 5)),w.length ≤ 3*P+C ∧ π x=y ∧
      ∀ i,M.evalFrom (e i) w=e (π i) := by
  classical
  let Route (n : ℕ) (z : Fin 5) := ∃ (u : List α) (p : Equiv.Perm (Fin 5)),
    u.length ≤ n ∧ p x=z ∧ ∀ i,M.evalFrom (e i) u=e (p i)
  let B (n : ℕ) := univ.filter (Route n)
  have mem (n : ℕ) (i : Fin 5) : i ∈ B n ↔ Route n i := by simp [B]
  have mono {n m : ℕ} (h : n ≤ m) : B n  ⊆  B m := by
    intro i hi
    obtain ⟨u,p,hu,hp,act⟩ := (mem _ _).mp hi
    exact (mem _ _).mpr ⟨u,p,hu.trans h,hp,act⟩
  have self (n : ℕ) : x ∈ B n := (mem _ _).mpr ⟨[],1,by simp,by simp,by simp⟩
  have step {n c : ℕ} {i : Fin 5} (p : Equiv.Perm (Fin 5))
      (rp : ∃ u : List α,u.length ≤ c ∧ ∀ j,M.evalFrom (e j) u=e (p j))
      (hi : i ∈ B n) : p i ∈ B (n+c) := by
    obtain ⟨u,q,lq,hq,aq⟩ := (mem _ _).mp hi
    obtain ⟨v,lv,av⟩ := rp
    exact (mem _ _).mpr ⟨u++v,q.trans p,by simp; omega,by simp [hq],
      by intro j; simp [DFA.evalFrom_of_append,aq,av]⟩
  apply (mem _ _).mp
  by_contra hy
  have grow (n m : ℕ) (h : m=n+P) (bound : m ≤ 3*P+C) :
      (B n).card < (B m).card := by
    subst m
    have ny : y ∉ B n := fun h => hy (mono (by omega) h)
    let c (i : Fin 5) := decide (i∈B n)
    obtain ⟨p,hp,i,hi,ho⟩ := cross c ⟨x,by simpa [c] using self n⟩ ⟨y,by simpa [c] using ny⟩
    have inB : i ∈ B n := by simpa [c] using hi
    have outB : p i ∉ B n := by simpa [c] using ho
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨mono (by omega), fun eq => outB (eq ▸ step p (raw p hp) inB)⟩
  have last : (B (3*P+C)).card < 5 := by
    have hn : B (3*P+C) ≠ univ := fun h => hy (by simp [h])
    have v := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hn⟩)
    simpa using v
  have pos : 0 < (B 0).card := card_pos.mpr ⟨x,self 0⟩
  have a := grow 0 P (by omega) (by omega)
  have b := grow P (2*P) (by omega) (by omega)
  have c := grow (2*P) (3*P) (by omega) (by omega)
  have u := grow C (P+C) (by omega) (by omega)
  have v := grow (P+C) (2*P+C) (by omega) (by omega)
  have w := grow (2*P+C) (3*P+C) (by omega) (by omega)
  have cmp (n m : ℕ) (h : n ≤ m) := card_le_card (mono h)
  have m0 := cmp 0 C (by omega)
  have m1 := cmp P (P+C) (by omega)
  have m2 := cmp (2*P) (2*P+C) (by omega)
  have m3 := cmp (3*P) (3*P+C) (by omega)
  have same {n z : ℕ} (t : z=n+C) (k : (B z).card ≤ (B n).card) :
      ∀ i∈B n,g i∈B n := by
    have eq : B n = B z := eq_of_subset_of_card_le (mono (by omega)) k
    intro i hi
    rw [eq,t]
    exact step g cheap hi
  have f0 := fixNext g (S:=∅) (T:=B 0) (empty_subset _) (by simp;omega)
    (by simp) (same (z:=C) (by omega) (by omega))
  have f1 := fixNext g (mono (show 0 ≤ P by omega)) (by omega) f0
    (same (z:=P+C) (by omega) (by omega))
  have f2 := fixNext g (mono (show P ≤ 2*P by omega)) (by omega) f1
    (same (z:=2*P+C) (by omega) (by omega))
  have f3 := fixNext g (mono (show 2*P ≤ 3*P by omega)) (by omega) f2
    (same (z:=3*P+C) (by omega) (by omega))
  have all := fixNext g (subset_univ (B (3*P))) (by simp; omega) f3 (by simp)
  exact ng (Equiv.ext (fun i => all i (mem_univ _)))

#print axioms hole
end FiveHoleDiscount
