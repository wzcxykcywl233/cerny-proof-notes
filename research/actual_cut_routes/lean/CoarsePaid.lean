import SaturatedRows

/-! Positive certificates built from actual raw words which map the chosen
physical pool into itself. The budget is the maximum price of a candidate,
not the sum of prices in a formal positive combination. -/
namespace CoarsePaid
open SaturatedRows
variable {I Q α : Type*} [Fintype I]

def Within (M : DFA α Q) (S : Set Q) (w : List α) : Prop :=
  ∀ x ∈ S, M.evalFrom x w ∈ S

theorem within_append {M : DFA α Q} {S : Set Q} {u v : List α}
    (first : Within M S u) (last : Within M S v) : Within M S (u++v) := by
  intro x hx
  simpa [DFA.evalFrom_of_append] using last _ (first x hx)

inductive Paid (M : DFA α Q) (e : I → Q) (S : Set Q) (L : ℕ) : Row Q → Prop
  | word (w : List α) (price : w.length ≤ L) (closed : Within M S w) : Paid M e S L (diff M e w)
  | zero : Paid M e S L 0
  | add {x y} : Paid M e S L x → Paid M e S L y → Paid M e S L (x+y)
  | scale (a : ℚ) (ha : 0 ≤ a) {x} : Paid M e S L x → Paid M e S L (a • x)

variable {M : DFA α Q} {e : I → Q} {S : Set Q} {L B : ℕ}

theorem mono {x} (hx : Paid M e S L x) (h : L ≤ B) : Paid M e S B x := by
  induction hx with
  | word w p c => exact .word w (p.trans h) c
  | zero => exact .zero
  | add _ _ ih jh => exact .add ih jh
  | scale a ha _ ih => exact .scale a ha ih

theorem realize {x} (hx : Paid M e S L x) (cut : Row Q →ₗ[ℚ] ℚ) (good : 0 < cut x) :
    ∃ w : List α, w.length ≤ L ∧ Within M S w ∧ 0 < cut (diff M e w) := by
  induction hx with
  | word w p c => exact ⟨w,p,c,good⟩
  | zero => simp at good
  | @add x y _ _ ih jh =>
    rw [map_add] at good
    by_cases h : 0 < cut x
    · exact ih h
    · apply jh
      linarith
  | scale a ha _ ih =>
    apply ih
    rw [map_smul,smul_eq_mul] at good
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha neg)) good

theorem next (M : DFA α Q) (e : I → Q) (u h : List α) :
    push (fun q => M.evalFrom q h) (diff M e u) = diff M e (u++h) - diff M e h := by
  unfold diff
  rw [map_sub,push_tally,push_tally]
  have app : row M e (u++h)=fun i => M.evalFrom (row M e u i) h := by
    funext i
    simp [row,DFA.evalFrom_of_append]
  rw [app]
  change _ = _ - _ - (_ - _)
  unfold row
  abel

/-- A real suffix is allowed to be singular on the original pool. Its
background defect is cancelled by already paid, positively realizable rows. -/
theorem transport (h : List α) (closed : Within M S h)
    (background : Paid M e S L (-(diff M e h))) {x} (price : Paid M e S L x) :
    Paid M e S (L+h.length) (push (fun q => M.evalFrom q h) x) := by
  induction price with
  | word w p c =>
    rw [next,sub_eq_add_neg]
    apply Paid.add
    · exact .word (w++h) (by simp; omega) (within_append c closed)
    · exact mono background (by omega)
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | scale a ha _ ih => rw [map_smul]; exact .scale a ha ih

theorem split (T : Submodule ℚ (Row Q)) (covered : ∀ x ∈ T, Paid M e S L x)
    (h : List α) (closed : Within M S h) (balanced : diff M e h ∈ T)
    {i j : Q} (same : atom i - atom j ∈ T) :
    Paid M e S (L+h.length) (atom (M.evalFrom i h) - atom (M.evalFrom j h)) := by
  have p := transport h closed (covered _ (T.neg_mem balanced)) (covered _ same)
  simpa only [map_sub,push_atom] using p

theorem lift {A : Type*} [AddCommGroup A] [Module ℚ A] (coarse : Row Q →ₗ[ℚ] A)
    (covered : ∀ t ∈ coarse.ker, Paid M e S L t) {x z : Row Q}
    (available : Paid M e S L z) (same : coarse x = coarse z) : Paid M e S L x := by
  have h : x-z ∈ coarse.ker := by
    rw [LinearMap.mem_ker,map_sub,same,sub_self]
  simpa only [sub_add_cancel] using Paid.add (covered _ h) available

#print axioms transport
#print axioms split
#print axioms lift
#print axioms realize
end CoarsePaid
