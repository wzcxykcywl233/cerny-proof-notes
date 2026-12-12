import PrimeGate

/-! In the unmerged-pair graph, a permutation costs at most K. A singular
gate is needed only at a vertex-transitive graph, whose number of edges
is a multiple of the prime degree. -/
namespace LongReturns.PrimeGate
open Finset DefectOneConnectivity ChromaticFive WeightedBallGrowth
variable {γ α Q : Type*}

private def fuel (r K S n : ℕ) := n*K+(n/r)*(S-K)

private theorem spend (r K S n m : ℕ) (pos : 0<r) (ks : K≤S) (less : m<n) :
    K+fuel r K S m≤fuel r K S n ∧
    (r∣n → S+fuel r K S m≤fuel r K S n) := by
  unfold fuel
  have short := Nat.mul_le_mul_right K (show m+1≤n by omega)
  rw [Nat.succ_mul] at short
  constructor
  · have := Nat.mul_le_mul_right (S-K) (show m/r≤n/r from Nat.div_le_div_right less.le)
    omega
  · intro div
    have v : m/r+1≤n/r := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.div_mul_cancel div];exact less)
    have := Nat.mul_le_mul_right (S-K) v
    rw [Nat.succ_mul] at this
    omega

theorem pairOdd {I : Type*} [Fintype I] (prime : Nat.Prime (Fintype.card I)) (odd : 2<Fintype.card I)
    (M : DFA α Q) (e : I → Q) (D : DFA γ I)
    (p : γ → ℕ) (K S : ℕ) (ks : K≤S) (cheap : ∀ a,p a≤K)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (raw : ∀ w : List γ,∃ t : List α,t.length≤cost p w ∧ ∀ i,M.evalFrom (e i) t=e (D.evalFrom i w))
    (h : List α) (hl : h.length≤S) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (singular : ¬Function.Injective s) (x y : I) : Cheap M (((Fintype.card I).choose 2)*K+(((Fintype.card I).choose 2)/(Fintype.card I))*(S-K)) (e x) (e y) := by
  classical
  let r := Fintype.card I
  let bad (B : ℕ) (i j : I) := ¬Cheap M B (e i) (e j)
  let U := (univ : Finset (I)).powersetCard 2
  let E (B : ℕ) := U.filter (fun Z => ∀ i∈Z,∀ j∈Z,i≠j → bad B i j)
  have size (B : ℕ) (Z) (hz : Z∈E B) : Z.card=2 :=
    (mem_powersetCard.mp (mem_filter.mp hz).1).2
  have edge (B : ℕ) (i j : I) : ({i,j} : Finset (I))∈E B ↔ bad B i j := by
    constructor
    · intro hZ
      have ne : i≠j := by
        intro eq
        have z := size B _ hZ
        simp [eq] at z
      exact (mem_filter.mp hZ).2 i (by simp) j (by simp) ne
    · intro b
      have ne : i≠j := fun eq => b (by rw [eq];exact Cheap.refl _ _ _)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,?_⟩
      intro a ha t ht atne
      simp only [mem_insert,mem_singleton] at ha ht
      rcases ha with rfl|rfl <;> rcases ht with rfl|rfl
      · exact (atne rfl).elim
      · exact b
      · exact fun h => b h.symm
      · exact (atne rfl).elim
  have gain (B C : ℕ) (f : I → I) (t : List α) (tl : t.length≤C)
      (act : ∀ i,M.evalFrom (e i) t=e (f i)) (i j : I) (b : bad B i j)
      (good : Cheap M B (e (f i)) (e (f j))) : (E (B+C)).card<(E B).card := by
    obtain ⟨v,vl,eq⟩ := good
    have ok : Cheap M (B+C) (e i) (e j) := by
      refine ⟨t++v,by rw [List.length_append];omega,?_⟩
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,eq]
    apply card_lt_card
    constructor
    · intro Z hZ
      obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (size _ _ hZ)
      apply (edge _ _ _).mpr
      rintro ⟨w,wl,we⟩
      exact (edge _ _ _).mp hZ ⟨w,by omega,we⟩
    · exact fun sub => (edge _ i j).mp (sub ((edge _ i j).mpr b)) ok
  obtain ⟨resetWord,z,reset⟩ := sync D s perm reach singular prime
  have done (n B : ℕ) (eqn : (E B).card=n) :
      Cheap M (B+fuel r K S n) (e x) (e y) := by
    induction n using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases ok : Cheap M B (e x) (e y)
      · obtain ⟨w,wl,we⟩ := ok
        exact ⟨w,by omega,we⟩
      have advance (C : ℕ) (less : (E (B+C)).card<n)
          (budget : C+fuel r K S (E (B+C)).card≤fuel r K S n) :
          Cheap M (B+fuel r K S n) (e x) (e y) := by
        obtain ⟨w,wl,we⟩ := ih _ less (B+C) rfl
        exact ⟨w,by omega,we⟩
      by_cases stable : ∀ a : γ,∀ i j,bad B i j → bad B (D.step i a) (D.step j a)
      swap
      · push Not at stable
        obtain ⟨a,i,j,b,good⟩ := stable
        obtain ⟨t,tl,act⟩ := raw [a]
        have bound : t.length≤K := tl.trans (by simpa using cheap a)
        have less := (gain B K (fun i => D.step i a) t bound act i j b (not_not.mp good)).trans_eq eqn
        exact advance K less (spend r K S n _ prime.pos ks less).1
      have closed (a : γ) (Z) (hZ : Z∈E B) : Z.image (fun i => D.step i a)∈E B := by
        obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (size _ _ hZ)
        rw [image_insert,image_singleton]
        exact (edge _ _ _).mpr (stable a i j ((edge _ _ _).mp hZ))
      obtain ⟨d,uniform⟩ := regular D perm reach (E B) closed
      have cnt : (E B).card*2=Fintype.card I*d := by
        have t := Finset.sum_card uniform
        rw [←t]
        simpa using (sum_congr (rfl : E B=E B) (size B)).symm
      have escape : ∃ i j,bad B i j ∧ Cheap M B (e (s i)) (e (s j)) := by
        by_contra! no
        let A := withGate D s
        have always (w : List (Option γ)) (i j : I) (b : bad B i j) :
            bad B (A.evalFrom i w) (A.evalFrom j w) := by
          induction w generalizing i j with
          | nil => exact b
          | cons a w ih =>
            cases a with
            | none => exact ih _ _ (no i j b)
            | some a => exact ih _ _ (stable a i j b)
        have impossible := always resetWord x y ok
        unfold A at impossible
        rw [reset,reset] at impossible
        exact impossible (Cheap.refl _ _ _)
      obtain ⟨i,j,b,good⟩ := escape
      have less := (gain B S s h hl gate i j b good).trans_eq eqn
      have dv : r ∣ n*2 := ⟨d,by rw [←eqn];exact cnt⟩
      have dvn := (prime.dvd_mul.mp dv).resolve_right (fun h => (Nat.not_le.mpr odd) (Nat.le_of_dvd (by decide) h))
      exact advance S less ((spend r K S n _ prime.pos ks less).2 dvn)
  have total : (E 0).card≤(Fintype.card I).choose 2 := by
    apply (card_le_card (filter_subset _ U)).trans
    unfold U
    rw [card_powersetCard,card_univ]
  obtain ⟨w,wl,we⟩ := done _ 0 rfl
  have a := Nat.mul_le_mul_right K total
  have b := Nat.mul_le_mul_right (S-K) (Nat.div_le_div_right (c:=r) total)
  rw [Nat.zero_add] at wl
  exact ⟨w,wl.trans (Nat.add_le_add a b),we⟩

theorem pair (M : DFA α Q) (e : Fin 7 → Q) (D : DFA γ (Fin 7))
    (p : γ → ℕ) (K S : ℕ) (ks : K≤S) (cheap : ∀ a,p a≤K)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (raw : ∀ w : List γ,∃ t : List α,t.length≤cost p w ∧ ∀ i,M.evalFrom (e i) t=e (D.evalFrom i w))
    (h : List α) (hl : h.length≤S) (s : Fin 7 → Fin 7) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (singular : ¬Function.Injective s) (x y : Fin 7) : Cheap M (18*K+3*S) (e x) (e y) := by
  obtain ⟨w,wl,we⟩ := pairOdd (I:=Fin 7) (by norm_num) (by decide) M e D p K S ks cheap perm reach raw h hl s gate singular x y
  rw [Fintype.card_fin,show Nat.choose 7 2=21 by decide,show 21/7=3 by decide] at wl
  exact ⟨w,by omega,we⟩

#print axioms pairOdd
#print axioms pair
end LongReturns.PrimeGate
