import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Original-word windows for the rank-six branch

The two small-state questions include the induced permutations on the
actual image. H3 concerns a six-state image with long first return time.
H4 is a cost estimate for two independent words with images of size at
most six and at most five. Together they settle the strongly connected case from 15 to
21 states, without using the exclusions of the parent. Based on the
rank-six sections of cerny-proof-notes by @wzcxykcywl233.
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset
/-- A rank-six letter and the absence of short rank-five words force an
actual permutation on the image. The bound is on the middle word only. -/
theorem returns {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (K : ℕ) (safe : ∀ u : List α,u.length≤K+2 → 6≤(univ.image (fun q => M.evalFrom q u)).card)
    (v : List α) (vl : v.length≤K) :
    Set.BijOn (fun q => M.evalFrom q (v++[a]))
      (↑(univ.image (fun q => M.step q a)) : Set Q)
      (↑(univ.image (fun q => M.step q a)) : Set Q) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let f (q : Q) := M.evalFrom q (v++[a])
  have sub : S.image f ⊆ S := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨M.evalFrom p v,mem_univ _,by simp [f,DFA.evalFrom_of_append]⟩
  have sz : S.card ≤ (S.image f).card := by
    have b := safe (a::(v++[a])) (by simp;omega)
    change S.card=6 at rank
    rw [rank]
    simpa only [S,f,image_image,Function.comp_def,DFA.evalFrom_cons] using b
  have eq := eq_of_subset_of_card_le sub sz
  change Set.BijOn f (↑S : Set Q) (↑S : Set Q)
  refine ⟨fun x hx => sub (mem_image_of_mem f hx),card_image_iff.mp (congrArg Finset.card eq),?_⟩
  intro y hy
  exact mem_image.mp (show y∈S.image f by rw [eq];exact hy)


def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    Fintype.card σ = 13 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (a : α) → (univ.image (fun q => M.step q a)).card = 6 →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ t : List α,t.length≤4 → 6≤(univ.image (fun q => M.evalFrom q t)).card) →
    (∀ v : List α,v.length≤2 →
      Set.BijOn (fun q => M.evalFrom q (v++[a]))
        (↑(univ.image (fun q => M.step q a)) : Set σ)
        (↑(univ.image (fun q => M.step q a)) : Set σ)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    Fintype.card σ = 14 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (Fintype.card σ)^2 + 9 * p.length ≤ 3 * (Fintype.card σ - 1)^2 →
      ¬ ∃ x y z : σ, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (a : α) → (univ.image (fun q => M.step q a)).card = 6 →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ t : List α,t.length≤5 → 6≤(univ.image (fun q => M.evalFrom q t)).card) →
    (∀ v : List α,v.length≤3 →
      Set.BijOn (fun q => M.evalFrom q (v++[a]))
        (↑(univ.image (fun q => M.step q a)) : Set σ)
        (↑(univ.image (fun q => M.step q a)) : Set σ)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H3 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → (∀ x y,∃ w : List α,M.evalFrom x w=y) →
    (a : α) → (univ.image (fun q => M.step q a)).card=6 →
    15≤Fintype.card Q → Fintype.card Q≤21 →
    (∀ v : List α,v.length≤(if Fintype.card Q≤16 then 6 else
        if Fintype.card Q=17 then 8 else if Fintype.card Q≤19 then 9 else 10) →
      6≤(univ.image (fun q => M.evalFrom q v)).card) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2

def H4 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    M.IsSynchronizing → 6≤Fintype.card Q →
    (b : List α) → (univ.image (fun q => M.evalFrom q b)).card≤6 →
    (t : List α) → (univ.image (fun q => M.evalFrom q t)).card≤5 →
    (L : ℕ) →
    (9*t.length+3*b.length+11*Fintype.card Q≤L+34 ∨
      ((∀ x y,∃ w : List α,M.evalFrom x w=y) ∧
       ∃ k : ℕ,Fintype.card Q<5+3*k ∧
         9*t.length+3*b.length+10*Fintype.card Q+k≤L+30 ∧
         17*t.length+12*k+4*Fintype.card Q≤L+16)) →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L

/-- None of the parent's extra exclusions are needed in this interval. -/
theorem fromFifteen (long : H3) (cheap : H4)
    {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=6)
    (lo : 15≤Fintype.card Q) (hi : Fintype.card Q≤21) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases all : ∀ v : List α,v.length≤(if Fintype.card Q≤16 then 6 else
        if Fintype.card Q=17 then 8 else if Fintype.card Q≤19 then 9 else 10) →
      6≤(univ.image (fun q => M.evalFrom q v)).card
  · exact long M hs reach a rank lo hi all
  push Not at all
  obtain ⟨t,tl,tr⟩ := all
  have enough (N k : ℕ) (n : Fintype.card Q=N) (room : N<5+3*k)
      (b : 12*t.length+10*N+k≤(N-1)^2+30) (d : 17*t.length+12*k+4*N≤(N-1)^2+16) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
    cheap M hs (by omega) t (by omega) t (by omega) _
      (Or.inr ⟨reach,k,by omega,by rw [n];omega,by rw [n];exact d⟩)
  have bounds : Fintype.card Q=15 ∨ Fintype.card Q=16 ∨ Fintype.card Q=17 ∨ Fintype.card Q=18 ∨
      Fintype.card Q=19 ∨ Fintype.card Q=20 ∨ Fintype.card Q=21 := by omega
  rcases bounds with n|n|n|n|n|n|n <;> norm_num [n] at tl
  · apply enough 15 4 n (by decide) <;> norm_num <;> omega
  · apply enough 16 4 n (by decide) <;> norm_num <;> omega
  · apply enough 17 5 n (by decide) <;> norm_num <;> omega
  · apply enough 18 5 n (by decide) <;> norm_num <;> omega
  · apply enough 19 5 n (by decide) <;> norm_num <;> omega
  · apply enough 20 6 n (by decide) <;> norm_num <;> omega
  · apply enough 21 6 n (by decide) <;> norm_num <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro low mid long cheap α Q inst dec M hn hs reach hard norank3 excluded top has none
  classical
  obtain ⟨a,rank⟩ := has
  by_cases big : 15≤Fintype.card Q
  · exact fromFifteen long cheap M hs reach a rank big top
  by_cases n : Fintype.card Q=13
  · by_cases safe : ∀ t : List α,t.length≤4 → 6≤(univ.image (fun q => M.evalFrom q t)).card
    · exact low M n hs reach hard norank3 excluded a rank none safe (returns M a rank 2 safe)
    push Not at safe
    obtain ⟨t,tl,bad⟩ := safe
    exact cheap M hs (by omega) [a] rank.le t (by omega) _
      (Or.inr ⟨reach,3,by omega,by norm_num [n];omega,by norm_num [n];omega⟩)
  · have eq : Fintype.card Q=14 := by omega
    by_cases safe : ∀ t : List α,t.length≤5 → 6≤(univ.image (fun q => M.evalFrom q t)).card
    · exact mid M eq hs reach hard norank3 excluded a rank none safe (returns M a rank 3 safe)
    push Not at safe
    obtain ⟨t,tl,bad⟩ := safe
    exact cheap M hs (by omega) [a] rank.le t (by omega) _
      (Or.inl (by norm_num [eq];omega))

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
