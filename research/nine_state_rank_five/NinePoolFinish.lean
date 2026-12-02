import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-!
Nine labels for the two physical pools. Labels 0,1,2,3 are the first pool,
with far point 3. The other representatives are 4,5,6, followed by near point
7 and far point 8. Label 4 is chosen as the mate for the first pool's exit.
-/
namespace NinePoolFinish

private def rep (b : Fin 3) : Fin 9 := ⟨4+b.val, by omega⟩

private def ends (b c : Fin 3) : Fin 12 → (Fin 9 × Fin 9) :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3),
    (7,rep b), (8,rep c), (8,0), (8,1), (8,2), (3,4)]

private def edge (b c : Fin 3) (k : Fin 12) : Finset (Fin 9) :=
  {(ends b c k).1, (ends b c k).2}

private theorem count (b c : Fin 3) :
    (Finset.univ.image (edge b c)).card = 12 ∧
      Finset.univ.image (edge b c) ⊆ Finset.univ.powersetCard 2 := by
  fin_cases b <;> fin_cases c <;> decide

/-- The structural proof supplies three original words, potentially different
colors for the two extra points, and one short rank-four entrance. -/
theorem finish {α : Type*} (M : DFA α (Fin 9)) (sync : M.IsSynchronizing)
    (u g crossing back : List α) (entry : u.length ≤ 4)
    (rank : (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4)
    (hg : g.length ≤ 4) (hc : crossing.length ≤ 5) (hb : back.length ≤ 2)
    (b c : Fin 3)
    (inside : ∀ q : Fin 9, q.val < 4 → M.evalFrom q g = M.evalFrom 0 g)
    (near : M.evalFrom 7 g = M.evalFrom (rep b) g)
    (far : M.evalFrom 8 g = M.evalFrom (rep c) g)
    (outward : ∀ q : Fin 9, q.val < 3 → M.evalFrom 8 crossing = M.evalFrom q crossing)
    (inward : M.evalFrom 3 back = M.evalFrom 4 back) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 64 := by
  classical
  have tagged (k : Fin 12) : ∃ v : List α, v.length ≤ 5 ∧
      M.evalFrom (ends b c k).1 v = M.evalFrom (ends b c k).2 v := by
    have same (i j : Fin 9) (hi : i.val < 4) (hj : j.val < 4) :=
      (inside i hi).trans (inside j hj).symm
    fin_cases k
    · exact ⟨g, by omega, same 0 1 (by decide) (by decide)⟩
    · exact ⟨g, by omega, same 0 2 (by decide) (by decide)⟩
    · exact ⟨g, by omega, same 0 3 (by decide) (by decide)⟩
    · exact ⟨g, by omega, same 1 2 (by decide) (by decide)⟩
    · exact ⟨g, by omega, same 1 3 (by decide) (by decide)⟩
    · exact ⟨g, by omega, same 2 3 (by decide) (by decide)⟩
    · exact ⟨g, by omega, near⟩
    · exact ⟨g, by omega, far⟩
    · exact ⟨crossing, hc, outward 0 (by decide)⟩
    · exact ⟨crossing, hc, outward 1 (by decide)⟩
    · exact ⟨crossing, hc, outward 2 (by decide)⟩
    · exact ⟨back, by omega, inward⟩
  obtain ⟨n,hP⟩ := count b c
  have small (T) (h : T ∈ Finset.univ.image (edge b c)) :
      ∃ v : List α, v.length ≤ 5 ∧ (T.image (fun q => M.evalFrom q v)).card ≤ 1 := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v,hv,eq⟩ := tagged k
    exact ⟨v,hv,by simp [edge, eq]⟩
  obtain ⟨w,hw,h⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.pair_pool_reset
    M sync (by decide) u rank (Finset.univ.image (edge b c)) 5 hP small
  rw [n] at h
  norm_num [Nat.choose] at h
  exact ⟨w,hw,by omega⟩

#print axioms finish
end NinePoolFinish
