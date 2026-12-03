import PhysicalOrbitPrice

/-! Original alphabet output for the weighted single-point locator. -/
namespace OrbitLocator
open SaturatedRows PhysicalOrbitLayers PhysicalOrbitPrice MarkedPrices
variable {A I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

def expand {J : ℕ} (v : List A) (w : List (Window A J)) := w.flatMap fun u => u.val++v

theorem size {J : ℕ} (v : List A) (w : List (Window A J)) :
    (expand v w).length=cost (fun u : Window A J => v.length+u.val.length) w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    change ((u.val++v)++expand v w).length=_
    simp only [List.length_append,ih,cost_cons];omega

omit [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] in
theorem real {J : ℕ} (v : List A) (correct : ∀ q,e (c q)=M.evalFrom q v)
    (w : List (Window A J)) (i : I) :
    M.evalFrom (e i) (expand v w)=e ((menu M e c J).evalFrom i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons u w ih =>
    change M.evalFrom (e i) ((u.val++v)++expand v w)=e ((menu M e c J).evalFrom (ret M e c u.val i) w)
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,←correct]
    exact ih _

omit [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] in
theorem acts {J : ℕ} (one : ∀ u : Window A J,Function.Injective (ret M e c u.val))
    (w : List (Window A J)) : Function.Injective (fun i => (menu M e c J).evalFrom i w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons u w ih => exact ih.comp (one u)

theorem physical (sc : ∀ x y : Q,∃ u : List A,M.evalFrom x u=y)
    (ein : Function.Injective e) (v : List A) (correct : ∀ q,e (c q)=M.evalFrom q v)
    (J : ℕ) (one : ∀ u : Window A (J+1),Function.Injective (ret M e c u.val))
    (x y : I) (same : label M e c (J+1) x=label M e c (J+1) y) :
    ∃ (u : List A) (g : Equiv.Perm I),g x=y ∧ (∀ i,M.evalFrom (e i) u=e (g i)) ∧
      u.length≤(Fintype.card I-1)*(v.length+1)+(Fintype.card Q-Fintype.card I) := by
  classical
  obtain ⟨w,endpt,spent⟩:=bound M e c sc ein J v.length one x y same
  let perm:=Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (acts M e c one w))
  exact ⟨expand v w,perm,endpt,real M e c v correct w,(size v w).le.trans spent⟩

theorem syncPhysical (hs : M.IsSynchronizing)
    (ein : Function.Injective e) (v : List A) (correct : ∀ q,e (c q)=M.evalFrom q v)
    (J : ℕ) (one : ∀ u : Window A (J+1),Function.Injective (ret M e c u.val))
    (x y : I) (same : label M e c (J+1) x=label M e c (J+1) y) :
    ∃ (u : List A) (g : Equiv.Perm I),g x=y ∧ (∀ i,M.evalFrom (e i) u=e (g i)) ∧
      u.length≤(Fintype.card I-1)*(v.length+1)+(Fintype.card Q-Fintype.card I) := by
  classical
  obtain ⟨w,endpt,spent⟩:=syncBound M e c hs ein J v.length one x y same
  let perm:=Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (acts M e c one w))
  exact ⟨expand v w,perm,endpt,real M e c v correct w,(size v w).le.trans spent⟩

#print axioms physical
#print axioms syncPhysical
end OrbitLocator
