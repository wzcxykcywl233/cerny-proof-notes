import InnovationObservation

/-! Count genuine words modulo an invisible invariant subspace. Each tag
charges only its increment inside the actual cyclic/observable quotient of
the current target. -/
namespace InnovationRelative
open Module InnovationOrbit
open InnovationMasks (bits free)
variable {K V A J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem escape (T P : A → Module.End K V) (on : J → A → Bool) (D : J → Submodule K V) (Z U C : Submodule K V)
    (uc : U ≤ C) (uz : U ≤ Z) (us : ∀ a,Stable U (T a)) (cs : ∀ a,Stable C (T a))
    (approx : ∀ a,¬free on a → P a∈Algebra.adjoin K (T '' {u | free on u}))
    (errors : ∀ a j,on j a=true → LinearMap.range (T a-P a) ≤ D j)
    (h : V) (hc : h∈C) (possible : ∃ u : List A,orbit T h u∉Z) :
    ∃ u : List A,u.length ≤ finrank K C-finrank K U-1 ∧
      (∀ j,high (on j) u ≤ min (finrank K C-finrank K U-1) (finrank K (C ⊓ D j : Submodule K V)-finrank K (U ⊓ D j : Submodule K V))) ∧ orbit T h u∉Z := by
  classical
  let W (n : ℕ) (d : J → ℕ) := U ⊔ InnovationMasks.space T h on n d
  have wordIn (B : Submodule K V) (st : ∀ a,Stable B (T a)) (hh : h∈B) (w : List A) : orbit T h w∈B := by
    induction w with
    | nil => exact hh
    | cons a w ih => exact st a _ ih
  have ceiling (n : ℕ) (d : J → ℕ) : W n d ≤ C := sup_le uc (Submodule.span_le.mpr (by
    rintro x ⟨w,_,_,rfl⟩;exact wordIn C cs hc w))
  have start (n : ℕ) (d : J → ℕ) : h∈W n d :=
    (show InnovationMasks.space T h on n d ≤ W n d from le_sup_right) (InnovationMasks.seed T h on n d)
  have inc (n : ℕ) (d : J → ℕ) (a : A) : W n d ≤ W (n+1) (fun j => d j+bits on a j) :=
    sup_le_sup_left (InnovationMasks.mono T h on (by omega) (fun j => by omega)) U
  have add (n : ℕ) (d : J → ℕ) (a : A) : W n d ≤ (W (n+1) (fun j => d j+bits on a j)).comap (T a) :=
    sup_le (fun x hx => (show U ≤ W _ _ from le_sup_left) (us a x hx))
      (fun _ hx => (show InnovationMasks.space T h on (n+1) _ ≤ W _ _ from le_sup_right) (InnovationMasks.next T h on n d a hx))
  let cap := finrank K C-finrank K U-1
  let room j := finrank K (C ⊓ D j : Submodule K V)-finrank K (U ⊓ D j : Submodule K V)
  let Goal := ∃ u : List A,u.length ≤ cap ∧ (∀ j,high (on j) u ≤ min cap (room j)) ∧ orbit T h u∉Z
  have loop (r : ℕ) : ∀ (n : ℕ) (d : J → ℕ),finrank K C-finrank K (W n d)=r →
      n+1+finrank K U ≤ finrank K (W n d) → (∀ j,d j+finrank K (U ⊓ D j : Submodule K V) ≤ finrank K (W n d ⊓ D j : Submodule K V)) →
      (∀ j,d j ≤ n) → Goal := by
    induction r using Nat.strong_induction_on with
    | h r prev =>
      intro n d rem dim register short
      by_cases ready : ¬W n d ≤ Z
      · have out : ¬InnovationMasks.space T h on n d ≤ Z := fun rev => ready (sup_le uz rev)
        obtain ⟨u,ul,uh,reading⟩ := InnovationMasks.realWord T h on n d Z out
        have top := Submodule.finrank_mono (ceiling n d)
        refine ⟨u,by dsimp [cap];omega,?_,reading⟩
        intro j;have total := Submodule.finrank_mono (inf_le_inf_right (D j) (ceiling n d))
        have a := uh j;have b := register j;have c := short j;dsimp [cap,room];omega
      push Not at ready
      have pick : ∃ a,¬Stable (W n d) (T a) := by
        by_contra! closed
        obtain ⟨w,off⟩ := possible
        exact off (ready (wordIn (W n d) closed (start n d) w))
      have onward (a : A) (bad : ¬Stable (W n d) (T a))
          (pay : ∀ j,d j+bits on a j+finrank K (U ⊓ D j : Submodule K V) ≤ finrank K (W (n+1) (fun i => d i+bits on a i) ⊓ D j : Submodule K V)) : Goal := by
        let d' i := d i+bits on a i
        have grow : W n d<W (n+1) d' := lt_of_le_not_ge (inc n d a) (by
          intro bk;apply bad;intro x hx;exact bk (add n d a hx))
        have jump := Submodule.finrank_lt_finrank_of_lt grow
        have top := Submodule.finrank_mono (ceiling (n+1) d')
        apply prev (finrank K C-finrank K (W (n+1) d')) (by omega) (n+1) d' rfl (by omega) pay
        intro j;have old := short j;dsimp [d',bits];split <;> omega
      have skip (a : A) (j : J) (off : on j a=false) :
          d j+bits on a j+finrank K (U ⊓ D j : Submodule K V) ≤ finrank K (W (n+1) (fun i => d i+bits on a i) ⊓ D j : Submodule K V) := by
        simpa [bits,off] using (register j).trans (Submodule.finrank_mono (inf_le_inf_right (D j) (inc n d a)))
      by_cases cheap : ∀ a,free on a → Stable (W n d) (T a)
      · obtain ⟨a,bad⟩ := pick
        have costly : ¬free on a := fun h => bad (cheap a h)
        obtain ⟨x,hx,out⟩ : ∃ x∈W n d,T a x∉W n d := by by_contra! every;exact bad every
        have gp := InnovationMasks.generated T on (W n d) cheap (P a) (approx a costly) x hx
        let d' i := d i+bits on a i
        have added : T a x∈W (n+1) d' := add n d a hx
        apply onward a bad
        intro j
        by_cases hj : on j a=true
        swap
        · exact skip a j (by simpa using hj)
        have y : T a x-P a x∈W (n+1) d' ⊓ D j := ⟨(W _ _).sub_mem added (inc n d a gp),errors a j hj ⟨x,rfl⟩⟩
        have grow : W n d ⊓ D j<W (n+1) d' ⊓ D j := lt_of_le_not_ge (inf_le_inf_right _ (inc n d a)) (by
          intro rev;exact out (by simpa using (W n d).add_mem (rev y).1 gp))
        have jump := Submodule.finrank_lt_finrank_of_lt grow
        change d j+bits on a j+finrank K (U ⊓ D j : Submodule K V) ≤ finrank K (W (n+1) d' ⊓ D j : Submodule K V)
        have before := register j;simp [bits,hj];omega
      · push Not at cheap
        obtain ⟨a,hw,bad⟩ := cheap;exact onward a bad (fun j => skip a j (hw j))
  let d0 (_ : J) := 0
  have strict : U<W 0 d0 := lt_of_le_not_ge le_sup_left (by
    intro rev;obtain ⟨w,reading⟩ := possible
    exact reading (uz (wordIn U us (rev (start 0 d0)) w)))
  have init := Submodule.finrank_lt_finrank_of_lt strict
  apply loop _ 0 d0 rfl (by omega) _ (fun _ => le_rfl)
  intro j;simp only [d0,Nat.zero_add];apply Submodule.finrank_mono;exact inf_le_inf_right _ le_sup_left

#print axioms escape
end InnovationRelative
