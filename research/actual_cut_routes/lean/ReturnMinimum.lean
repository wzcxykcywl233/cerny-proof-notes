import ReturnInvariant

/-! Minimum rank is preserved on the image by bounded physical returns. -/
namespace ReturnMinimum
open Finset

abbrev Window (α : Type*) (d : ℕ) := {w : List α // w.length≤d}

def table {α Q R : Type*} (M : DFA α Q) (e : R→Q) (f : Q→R) (d : ℕ) : DFA (Window α d) R where
  start := f M.start
  accept := ∅
  step i w := f (M.evalFrom (e i) w.val)

def img {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (w : List α) : Finset Q :=
  univ.image (fun q => M.evalFrom q w)

theorem minimumWord {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) :
    ∃ w : List α,∀ v : List α,(img M w).card≤(img M v).card := by
  classical
  have existsRank : ∃ r : ℕ,∃ w : List α,(img M w).card=r := ⟨_,[],rfl⟩
  obtain ⟨w,wl⟩ := Nat.find_spec existsRank
  exact ⟨w,fun v => wl.trans_le (Nat.find_min' existsRank ⟨v,rfl⟩)⟩

/-- Starting with a minimum image of the return table, any physical word
still occupies at least as many distinct states. -/
theorem lower {α Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (M : DFA α Q) (e : R→Q) (ein : Function.Injective e) (f : Q→R) (onto : Function.Surjective f) :
    let A := table M e f (Fintype.card Q-Fintype.card R+1)
    ∀ z, (∀ u,(img A z).card≤(img A u).card) → ∀ w,(img A z).card≤(img M w).card := by
  classical
  let d := Fintype.card Q-Fintype.card R+1
  let A := table M e f d
  change ∀ z, (∀ u,(img A z).card≤(img A u).card) → ∀ w,(img A z).card≤(img M w).card
  intro z hz w
  let S := img A z
  let b (r : R) : S := ⟨A.evalFrom r z,mem_image_of_mem _ (mem_univ r)⟩
  have inside (x : List (Window α d)) :
      img A (z++x++z)⊆S := by
    rintro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [DFA.evalFrom_of_append]
    exact mem_image_of_mem _ (mem_univ _)
  have full (x : List (Window α d)) : img A (z++x++z)=S :=
    eq_of_subset_of_card_le (inside x) (hz _)
  let act (x : List (Window α d)) (i : S) : S := b (A.evalFrom i.val x)
  have ontoAct (x : List (Window α d)) : Function.Surjective (act x) := by
    intro i
    have inc : i.val∈img A (z++x++z) := (full x).symm ▸ i.property
    obtain ⟨r,_,eq⟩ := mem_image.mp inc
    exact ⟨b r,Subtype.ext (by simpa [act,b,DFA.evalFrom_of_append] using eq)⟩
  let U : Submodule ℚ (R→ℚ) := {
    carrier := {g | ∀ x : List (Window α d), ∑ i : S,g (A.evalFrom i.val x)=0}
    zero_mem' := by simp
    add_mem' := by
      intro g h hg hh x
      simp only [Pi.add_apply,Finset.sum_add_distrib,hg x,hh x,add_zero]
    smul_mem' := by
      intro c g hg x
      simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,hg x,mul_zero] }
  have keep : ∀ x : List α,x.length≤d → ∀ g∈U,(fun i => g (f (M.evalFrom (e i) x)))∈U := by
    intro x xl g hg t
    have stepEq := hg (t++[⟨x,xl⟩])
    simpa [DFA.evalFrom_of_append,A,table] using stepEq
  let send (i : S) := b (f (M.evalFrom (e i.val) w))
  have reaches : Function.Surjective send := by
    intro j
    by_contra miss
    have no (i : S) : send i≠j := fun eq => miss ⟨i,eq⟩
    let g (r : R) : ℚ := (if b r=j then (Fintype.card S : ℚ) else 0)-1
    have green : g∈U := by
      intro x
      let π : Equiv.Perm S := Equiv.ofBijective (act x) ((Finite.surjective_iff_bijective).mp (ontoAct x))
      let v (q : S) : ℚ := (if q=j then (Fintype.card S : ℚ) else 0)-1
      change ∑ i : S,v (π i)=0
      rw [Equiv.sum_comp π v]
      simp [v,Finset.sum_sub_distrib]
    have all := ReturnInvariant.extend M e ein f onto U keep w g green
    have atStart := all ([] : List (Window α d))
    have hollow (i : S) : g (f (M.evalFrom (e i.val) w))=(-1:ℚ) := by
      simp [g,show b (f (M.evalFrom (e i.val) w))≠j from no i]
    simp only [DFA.evalFrom_nil,hollow] at atStart
    have pos : 0<Fintype.card S := Fintype.card_pos_iff.mpr ⟨j⟩
    simp at atStart
    exact (Finset.nonempty_iff_ne_empty.mp ⟨j.val,j.property⟩) atStart
  let D := img M w
  let out (i : S) : D := ⟨M.evalFrom (e i.val) w,mem_image_of_mem _ (mem_univ _)⟩
  let last (q : D) : S := b (f q.val)
  have cover : Function.Surjective last := fun j => by
    obtain ⟨i,hi⟩ := reaches j
    exact ⟨out i,hi⟩
  simpa [S,D] using Fintype.card_le_of_surjective last cover
#print axioms lower
end ReturnMinimum
