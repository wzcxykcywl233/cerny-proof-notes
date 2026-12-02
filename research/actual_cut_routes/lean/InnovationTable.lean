import InnovationAmortized

/-! Start with only the raw transition table, an original prefix, and a
collection of original middle words. Each return is the chosen middle
word followed by the same prefix. Its image and induced map are concrete. -/
namespace InnovationTable
open Finset Module InnovationColumns
variable {Q α A J : Type*} [Fintype Q] [DecidableEq Q]

def image (M : DFA α Q) (v : List α) := univ.image (fun q => M.evalFrom q v)

abbrev Core (M : DFA α Q) (v : List α) := ↥(image M v)

def rtn (middle : A → List α) (v : List α) (g : A) := middle g++v

def row (M : DFA α Q) (v : List α) (middle : A → List α) (g : A) (i : Core M v) : Core M v :=
  ⟨M.evalFrom i.val (rtn middle v g),by
    rw [rtn,DFA.evalFrom_of_append];exact mem_image_of_mem _ (mem_univ _)⟩

theorem acts (M : DFA α Q) (v : List α) (middle : A → List α) (g : A) (i : Core M v) :
    M.evalFrom i.val (rtn middle v g)=(row M v middle g i).val := rfl

theorem start (M : DFA α Q) (v : List α) (q : Q) : ∃ i : Core M v,M.evalFrom q v=i.val :=
  ⟨⟨_,mem_image_of_mem _ (mem_univ q)⟩,rfl⟩

theorem read (M : DFA α Q) (v : List α) (middle : A → List α) (w : List A) (i : Core M v) :
    (walk (row M v middle) i w).val=M.evalFrom i.val ((w.map (rtn middle v)).flatten) := by
  induction w generalizing i with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons,List.flatten_cons,DFA.evalFrom_of_append,walk]
    exact ih (row M v middle g i)

theorem coreSync (M : DFA α Q) (v : List α) (middle : A → List α)
    (works : ∃ w : List A,∃ z : Q,∀ i : Core M v,M.evalFrom i.val ((w.map (rtn middle v)).flatten)=z) :
    ∃ w : List A,∃ z,∀ i,walk (row M v middle) i w=z := by
  obtain ⟨w,z,hh⟩ := works
  obtain ⟨i,_⟩ := start M v M.start
  exact ⟨w,walk _ i w,fun j => Subtype.ext ((read M v middle w j).trans ((hh j).trans ((hh i).symm.trans (read _ _ _ _ _).symm)))⟩

/-- The general physical entrance: neither the original alphabet nor the
    test/correction words are required to have a rank bound. -/
theorem raw [Fintype J] (M : DFA α Q) (v : List α) (middle : A → List α) (m : Core M v → ℕ) (pos : ∀ i,0 < m i)
    (on : Finset (Core M v) → J → A → Bool) (D : Finset (Core M v) → J → Submodule ℝ (Core M v → ℝ))
    (control : ∀ S,InnovationTagged.Control (row M v middle) (on S) (D S))
    (sync : ∃ w : List A,∃ z : Q,∀ i : Core M v,M.evalFrom i.val ((w.map (rtn middle v)).flatten)=z)
    (base : Finset (Core M v) → ℕ) (delta : Finset (Core M v) → J → ℕ)
    (upper : ∀ S g,(rtn middle v g).length ≤ InnovationTagged.price (base S) (delta S) (on S) g)
    (L σ : ℕ → ℕ) (cap : ∀ S : Finset (Core M v),S.Nonempty → S≠univ → InnovationTagged.bound (image M v).card (base S) (delta S)
      (fun j => finrank ℝ (D S j)) ≤ L (mass m S))
    (repair : InnovationAmortized.Repairs M Subtype.val (row M v middle) m (fun g => (rtn middle v g).length) σ) (x : Core M v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ v.length+InnovationLevels.bank (fun h => L h+σ h) (m x) (mass m univ) :=
  InnovationAmortized.raw M Subtype.val v (start M v) (row M v middle) m pos (rtn middle v) (acts M v middle)
    on D control (coreSync M v middle sync) base delta upper L σ (fun S ne pr => by simpa [Core] using cap S ne pr) repair x

#print axioms raw
end InnovationTable
