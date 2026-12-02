import InnovationOrbit

/-! The representation of a word controls the number of letters carrying
each tag simultaneously. A tag can mark an arbitrary subset of the inputs. -/
namespace InnovationMasks
open InnovationOrbit Module
variable {K V A J : Type*} [Field K] [AddCommGroup V] [Module K V]

def bits (on : J → A → Bool) (a : A) (j : J) : ℕ := if on j a then 1 else 0

def free (on : J → A → Bool) (a : A) : Prop := ∀ j,on j a=false

def space (T : A → Module.End K V) (h : V) (on : J → A → Bool) (n : ℕ) (d : J → ℕ) : Submodule K V :=
  Submodule.span K {x | ∃ w : List A,w.length ≤ n ∧ (∀ j,high (on j) w ≤ d j) ∧ orbit T h w=x}

theorem seed (T : A → Module.End K V) (h : V) (on : J → A → Bool) (n : ℕ) (d : J → ℕ) : h∈space T h on n d :=
  Submodule.subset_span ⟨[],by simp,fun _ => by simp [high],rfl⟩

theorem mono (T : A → Module.End K V) (h : V) (on : J → A → Bool) {n n' : ℕ} {d d' : J → ℕ}
    (l : n ≤ n') (dc : ∀ j,d j ≤ d' j) : space T h on n d ≤ space T h on n' d' := by
  apply Submodule.span_mono
  rintro x ⟨w,wl,wh,hx⟩
  exact ⟨w,wl.trans l,fun j => (wh j).trans (dc j),hx⟩

theorem next (T : A → Module.End K V) (h : V) (on : J → A → Bool) (n : ℕ) (d : J → ℕ) (a : A) :
    space T h on n d ≤ (space T h on (n+1) (fun j => d j+bits on a j)).comap (T a) := by
  apply Submodule.span_le.mpr
  rintro x ⟨w,wl,wh,rfl⟩
  exact Submodule.subset_span ⟨a::w,by simp;omega,fun j => by dsimp [high,bits];exact Nat.add_le_add_right (wh j) _,rfl⟩

theorem generated (T : A → Module.End K V) (on : J → A → Bool) (W : Submodule K V)
    (cheap : ∀ a,free on a → Stable W (T a)) (p : Module.End K V)
    (hp : p∈Algebra.adjoin K (T '' {a | free on a})) : Stable W p := by
  have incl : Algebra.adjoin K (T '' {a | free on a}) ≤ keepers W := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩;exact cheap a ha
  exact incl hp

theorem realWord (T : A → Module.End K V) (h : V) (on : J → A → Bool) (n : ℕ) (d : J → ℕ)
    (W : Submodule K V) (no : ¬space T h on n d ≤ W) :
    ∃ w : List A,w.length ≤ n ∧ (∀ j,high (on j) w ≤ d j) ∧ orbit T h w∉W := by
  by_contra! all
  apply no
  apply Submodule.span_le.mpr
  rintro x ⟨w,wl,wh,rfl⟩;exact all w wl wh

end InnovationMasks
