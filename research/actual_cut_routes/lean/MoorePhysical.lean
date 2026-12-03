import MooreUnit

/-! The measured short-prefix rows and the actual Moore quotient, with the
same physical alphabet and the same suffix colour observations. -/
namespace MoorePhysical
open MooreUnit SaturatedRows Module
variable {Q I B α : Type*}

theorem after_prefix [Fintype I] (M : DFA α Q) (e : I → Q) (c : Q → B)
    (u w : List α) : see M c w (diff M e u) =
      tally (ret M e c (u++w)) - tally (ret M e c w) := by
  rw [projected]
  congr 2
  funext i
  simp [ret,row,DFA.evalFrom_of_append]

theorem prefix_hidden [Fintype I] (M : DFA α Q) (e : I → Q) (c : Q → B) (D j : ℕ)
    (short : ∀ w : List α, w.length < D → tally (ret M e c w) = tally (c ∘ e))
    {u : List α} (len : u.length+j < D) : diff M e u ∈ hidden M c j := by
  intro w hw
  rw [after_prefix,short (u++w) (by simp; omega),short w (by omega),sub_self]

/-- The same physical point-pair axis works for every allowable prefix.
The scalar depends only on the prefix, not on the particular suffix. -/
theorem actual_or_stable [Fintype I] [Fintype Q] (M : DFA α Q) (e : I → Q) (c : Q → B) (D j : ℕ)
    (short : ∀ w : List α, w.length < D → tally (ret M e c w) = tally (c ∘ e))
    (jd : j+1 < D) (one : finrank ℚ (hidden M c (j+1)) + 1 = finrank ℚ (hidden M c j)) :
    (∃ x y : Q, Same M c j x y ∧ ¬ Same M c (j+1) x y ∧
      ∀ u : List α, u.length+j < D → ∃ a : ℚ, ∀ w : List α, w.length ≤ j+1 →
        tally (ret M e c (u++w)) - tally (c ∘ e) =
          a • (atom (c (M.evalFrom x w)) - atom (c (M.evalFrom y w)))) ∨
    (∀ x y : Q, Same M c j x y → ∀ w : List α, Same M c j (M.evalFrom x w) (M.evalFrom y w)) := by
  rcases physical_or_stable M c j one with h | h
  · obtain ⟨x,y,old,fresh,line⟩ := h
    refine Or.inl ⟨x,y,old,fresh,?_⟩
    intro u len
    obtain ⟨a,spread⟩ := line _ (prefix_hidden M e c D j short len)
    refine ⟨a,?_⟩
    intro w wl
    have obs := spread w wl
    rwa [after_prefix,short w (by omega)] at obs
  · exact Or.inr h

def byType (M : DFA α Q) (c : Q → B) (j : ℕ) : Setoid Q where
  r := Same M c j
  iseqv :=
    ⟨fun _ _ _ => rfl,fun old w h => (old w h).symm,
      fun left right w h => (left w h).trans (right w h)⟩

abbrev Pt (M : DFA α Q) (c : Q → B) (j : ℕ) := Quotient (byType M c j)
def proj (M : DFA α Q) (c : Q → B) (j : ℕ) (x : Q) : Pt M c j := Quotient.mk _ x

def factor (M : DFA α Q) (c : Q → B) (j : ℕ)
    (keep : ∀ x y : Q, Same M c j x y → ∀ w : List α, Same M c j (M.evalFrom x w) (M.evalFrom y w)) :
    DFA α (Pt M c j) where
  step q a := Quotient.liftOn q (fun x => proj M c j (M.step x a))
    (fun x y h => Quotient.sound (keep x y h [a]))
  start := proj M c j M.start
  accept := (proj M c j) '' M.accept

def color (M : DFA α Q) (c : Q → B) (j : ℕ) : Pt M c j → B :=
  Quotient.lift c (fun _ _ h => h [] (Nat.zero_le _))

theorem project_word (M : DFA α Q) (c : Q → B) (j : ℕ)
    (keep : ∀ x y : Q, Same M c j x y → ∀ w : List α, Same M c j (M.evalFrom x w) (M.evalFrom y w))
    (x : Q) (w : List α) :
    (factor M c j keep).evalFrom (proj M c j x) w = proj M c j (M.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (M.step x a)

theorem read_color (M : DFA α Q) (c : Q → B) (j : ℕ)
    (keep : ∀ x y : Q, Same M c j x y → ∀ w : List α, Same M c j (M.evalFrom x w) (M.evalFrom y w))
    (x : Q) (w : List α) :
    color M c j ((factor M c j keep).evalFrom (proj M c j x) w) = c (M.evalFrom x w) := by
  rw [project_word]; rfl

theorem factor_sync (M : DFA α Q) (c : Q → B) (j : ℕ)
    (keep : ∀ x y : Q, Same M c j x y → ∀ w : List α, Same M c j (M.evalFrom x w) (M.evalFrom y w))
    (sync : M.IsSynchronizing) : (factor M c j keep).IsSynchronizing := by
  obtain ⟨w,q,hw⟩ := sync
  refine ⟨w,proj M c j q,?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | h a =>
    change (factor M c j keep).evalFrom (proj M c j a) w = _
    rw [project_word,hw]

#print axioms actual_or_stable
#print axioms read_color
#print axioms factor_sync
end MoorePhysical
