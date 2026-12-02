import InnovationOrbit

/-! A genuine word leaves the prescribed observation kernel with at most
`dim V - 1` letters. Expensive letters are furthermore bounded by the
single joint image space of their actual transition errors. -/
namespace InnovationCount
open Module InnovationOrbit
variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem escape (T P : A → Module.End K V) (b : A → Bool) (D Z : Submodule K V)
    (approx : ∀ a,b a=true → P a∈Algebra.adjoin K (T '' {u | b u=false}))
    (errors : ∀ a,b a=true → LinearMap.range (T a-P a) ≤ D)
    (h : V) (hn : h≠0) (possible : ∃ u : List A,orbit T h u∉Z) :
    ∃ u : List A,u.length ≤ finrank K V-1 ∧ high b u ≤ min (finrank K V-1) (finrank K D) ∧ orbit T h u∉Z := by
  classical
  let W (n d : ℕ) := space T h b n d
  have search (r : ℕ) : ∀ n d : ℕ,finrank K V-finrank K (W n d)=r →
      n+1 ≤ finrank K (W n d) → d ≤ finrank K (W n d ⊓ D : Submodule K V) → d ≤ n →
      ∃ u : List A,u.length ≤ finrank K V-1 ∧ high b u ≤ min (finrank K V-1) (finrank K D) ∧ orbit T h u∉Z := by
    induction r using Nat.strong_induction_on with
    | h r descend =>
      intro n d remaining dim registered fewer
      by_cases done : ¬W n d ≤ Z
      · obtain ⟨u,ul,uh,reading⟩ := real_word T h b n d Z done
        have ub := (W n d).finrank_le
        have db := Submodule.finrank_mono (show W n d ⊓ D ≤ D from inf_le_right)
        exact ⟨u,by omega,by omega,reading⟩
      push Not at done
      have pick : ∃ a,¬Stable (W n d) (T a) := by
        by_contra! valid
        obtain ⟨u,reading⟩ := possible
        have inside (v : List A) : orbit T h v∈W n d := by
          induction v with
          | nil => exact seed T h b n d
          | cons a v ih => exact valid a _ ih
        exact reading (done (inside u))
      have onward (a : A) (bad : ¬Stable (W n d) (T a)) (c : ℕ) (hcost : c=(if b a then 1 else 0))
          (pay : d+c ≤ finrank K (W (n+1) (d+c) ⊓ D : Submodule K V)) :
          ∃ u : List A,u.length ≤ finrank K V-1 ∧ high b u ≤ min (finrank K V-1) (finrank K D) ∧ orbit T h u∉Z := by
        have inc : W n d ≤ W (n+1) (d+c) := increases T h b (by omega) (by omega)
        have strict : W n d<W (n+1) (d+c) := lt_of_le_not_ge inc (by
          intro back;apply bad;intro x hx
          apply back
          rw [hcost]
          exact next T h b n d a hx)
        have jump := Submodule.finrank_lt_finrank_of_lt strict
        have top := (W (n+1) (d+c)).finrank_le
        have unit : c ≤ 1 := by rw [hcost];split <;> decide
        exact descend (finrank K V-finrank K (W (n+1) (d+c))) (by omega) (n+1) (d+c) rfl (by omega) pay (by omega)
      by_cases cheap : ∀ a,b a=false → Stable (W n d) (T a)
      · obtain ⟨a,bad⟩ := pick
        have costly : b a=true := by cases e : b a <;> simp_all
        obtain ⟨x,hx,out⟩ : ∃ x∈W n d,T a x∉W n d := by by_contra! every;exact bad every
        have gp := generated T b (W n d) cheap (P a) (approx a costly) x hx
        have inc : W n d ≤ W (n+1) (d+1) := increases T h b (by omega) (by omega)
        have added : T a x∈W (n+1) (d+1) := by simpa [W,costly] using next T h b n d a hx
        have money : T a x-P a x∈W (n+1) (d+1) ⊓ D :=
          ⟨(W _ _).sub_mem added (inc gp),errors a costly ⟨x,rfl⟩⟩
        have strict : W n d ⊓ D<W (n+1) (d+1) ⊓ D := lt_of_le_not_ge (inf_le_inf_right _ inc) (by
          intro rev
          have y := (rev money).1
          exact out (by simpa using (W n d).add_mem y gp))
        have increase := Submodule.finrank_lt_finrank_of_lt strict
        exact onward a bad 1 (by simp [costly]) (by omega)
      · push Not at cheap
        obtain ⟨a,free,bad⟩ := cheap
        have inc : W n d ≤ W (n+1) (d+0) := increases T h b (by omega) (by omega)
        have reg := Submodule.finrank_mono (inf_le_inf_right D inc)
        exact onward a bad 0 (by simp [free]) (by omega)
  have nonzero : W 0 0≠⊥ := by
    intro eq
    have mem : h∈W 0 0 := seed T h b 0 0
    rw [eq] at mem
    exact hn (by simpa using mem)
  have dim := (mt Submodule.finrank_eq_zero.mp nonzero)
  exact search _ 0 0 rfl (by omega) (by omega) (by omega)

#print axioms escape
end InnovationCount
