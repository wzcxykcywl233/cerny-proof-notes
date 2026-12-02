import InnovationMasks

/-! Simultaneous innovation counting for arbitrary overlapping price tags.
One final genuine word satisfies every dimension bound at once. -/
namespace InnovationJoint
open Module InnovationOrbit
open InnovationMasks (bits free)
variable {K V A J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem escape (T P : A → Module.End K V) (on : J → A → Bool) (D : J → Submodule K V) (Z : Submodule K V)
    (approx : ∀ a,¬free on a → P a∈Algebra.adjoin K (T '' {u | free on u}))
    (errors : ∀ a j,on j a=true → LinearMap.range (T a-P a) ≤ D j)
    (h : V) (hn : h≠0) (possible : ∃ u : List A,orbit T h u∉Z) :
    ∃ u : List A,u.length ≤ finrank K V-1 ∧ (∀ j,high (on j) u ≤ min (finrank K V-1) (finrank K (D j))) ∧ orbit T h u∉Z := by
  classical
  let W := InnovationMasks.space T h on
  let Goal := ∃ u : List A,u.length ≤ finrank K V-1 ∧ (∀ j,high (on j) u ≤ min (finrank K V-1) (finrank K (D j))) ∧ orbit T h u∉Z
  have search (r : ℕ) : ∀ (n : ℕ) (d : J → ℕ),finrank K V-finrank K (W n d)=r →
      n+1 ≤ finrank K (W n d) → (∀ j,d j ≤ finrank K (W n d ⊓ D j : Submodule K V)) → (∀ j,d j ≤ n) → Goal := by
    induction r using Nat.strong_induction_on with
    | h r descend =>
      intro n d rem dim registered fewer
      by_cases ready : ¬W n d ≤ Z
      · obtain ⟨u,ul,uh,reading⟩ := InnovationMasks.realWord T h on n d Z ready
        have ub := (W n d).finrank_le
        refine ⟨u,by omega,?_,reading⟩
        intro j
        have db := Submodule.finrank_mono (show W n d ⊓ D j ≤ D j from inf_le_right)
        have c := uh j;have v := fewer j;have m := registered j;omega
      push Not at ready
      have pick : ∃ a,¬Stable (W n d) (T a) := by
        by_contra! valid
        obtain ⟨u,reading⟩ := possible
        have inside (v : List A) : orbit T h v∈W n d := by
          induction v with
          | nil => exact InnovationMasks.seed T h on n d
          | cons a v ih => exact valid a _ ih
        exact reading (ready (inside u))
      have onward (a : A) (bad : ¬Stable (W n d) (T a))
          (pay : ∀ j,d j+bits on a j ≤ finrank K (W (n+1) (fun i => d i+bits on a i) ⊓ D j : Submodule K V)) : Goal := by
        let d' i := d i+bits on a i
        have inc : W n d ≤ W (n+1) d' := InnovationMasks.mono T h on (by omega) (fun i => by dsimp [d'];omega)
        have strict : W n d<W (n+1) d' := lt_of_le_not_ge inc (by
          intro back;apply bad;intro x hx;exact back (InnovationMasks.next T h on n d a hx))
        have jump := Submodule.finrank_lt_finrank_of_lt strict
        have top := (W (n+1) d').finrank_le
        apply descend (finrank K V-finrank K (W (n+1) d')) (by omega) (n+1) d' rfl (by omega) pay
        intro i;have q := fewer i;unfold d' bits;split <;> omega
      have known (a : A) (j : J) (cheap : on j a=false) : d j+bits on a j ≤ finrank K (W (n+1) (fun i => d i+bits on a i) ⊓ D j : Submodule K V) := by
        have inc : W n d ≤ W (n+1) (fun i => d i+bits on a i) := InnovationMasks.mono T h on (by omega) (fun i => by omega)
        simpa [bits,cheap] using (registered j).trans (Submodule.finrank_mono (inf_le_inf_right (D j) inc))
      by_cases cheap : ∀ a,free on a → Stable (W n d) (T a)
      · obtain ⟨a,bad⟩ := pick
        have purchase : ¬free on a := fun h => bad (cheap a h)
        obtain ⟨x,hx,out⟩ : ∃ x∈W n d,T a x∉W n d := by by_contra! every;exact bad every
        have gp := InnovationMasks.generated T on (W n d) cheap (P a) (approx a purchase) x hx
        let d' i := d i+bits on a i
        have inc : W n d ≤ W (n+1) d' := InnovationMasks.mono T h on (by omega) (fun i => by dsimp [d'];omega)
        have added : T a x∈W (n+1) d' := InnovationMasks.next T h on n d a hx
        apply onward a bad
        intro j
        by_cases hj : on j a=true
        swap
        · exact known a j (by simpa using hj)
        have y : T a x-P a x∈W (n+1) d' ⊓ D j := ⟨(W _ _).sub_mem added (inc gp),errors a j hj ⟨x,rfl⟩⟩
        have strict : W n d ⊓ D j<W (n+1) d' ⊓ D j := lt_of_le_not_ge (inf_le_inf_right _ inc) (by
          intro rev;have back := (rev y).1;exact out (by simpa using (W n d).add_mem back gp))
        have jump := Submodule.finrank_lt_finrank_of_lt strict
        change d j+bits on a j ≤ finrank K (W (n+1) d' ⊓ D j : Submodule K V)
        have before := registered j;simp [bits,hj];omega
      · push Not at cheap
        obtain ⟨a,freea,bad⟩ := cheap
        exact onward a bad (fun j => known a j (freea j))
  let d0 (_ : J) := 0
  have nonzero : W 0 d0≠⊥ := by
    intro eq
    have mem : h∈W 0 d0 := InnovationMasks.seed T h on 0 d0
    rw [eq] at mem;exact hn (by simpa using mem)
  have kd := mt Submodule.finrank_eq_zero.mp nonzero
  exact search _ 0 d0 rfl (by omega) (fun _ => Nat.zero_le _) (fun _ => le_rfl)

#print axioms escape
end InnovationJoint
