import Middle

/-! A two-colourable component of the graph of expensive pairs gives
a signed linear test. Other components may have arbitrary odd cycles.
This generalises the affine and pairSign arguments from SplitEleven. -/
namespace LongReturns.OrbitFee
open Finset ChromaticFive SplitWindow
variable {α Q I : Type} [Fintype Q]

theorem affine (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (B k : ℕ) (kp : 0<k) (f : I→ℚ) (nz : ∃ i,f i≠0)
    (zero : ∀ g : Fin k→I,(∀ i j,i≠j → ¬Cheap M B (e (g i)) (e (g j))) →
      ∑ i, f (g i)=0) : PairIn M k (B+Fintype.card Q) := by
  intro t _
  obtain ⟨i,hi⟩ := nz
  obtain ⟨q,rfl⟩ := onto i
  obtain ⟨w,wl,bad⟩ := breakAt k kp M hs (f ∘ c) t reach q hi
  let g (i : Fin k) := c (M.evalFrom (t i) w)
  have pos : 0<Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  by_contra fail
  apply bad
  apply zero g
  rintro i j ne ⟨z,zl,eff⟩
  apply fail
  exact ⟨i,j,ne,w++a::z,by simp;omega,
    by simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,g] using eff⟩

theorem sign (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (B : ℕ) (U : Finset I) (pos : U.Nonempty)
    (col : I → Fin 2) (ok : ∀ i∈U,∀ j∈U,col i=col j → Cheap M B (e i) (e j))
    (cross : ∀ x∈U,∀ y∉U,Cheap M B (e x) (e y)) : PairIn M 2 (B+Fintype.card Q) := by
  classical
  let f (i : I) : ℚ := if i∈U then (if col i=0 then 1 else -1) else 0
  obtain ⟨u,hu⟩:=pos
  apply affine M hs reach a e c onto entry B 2 (by decide) f ⟨u,by simp [f,hu];split <;> norm_num⟩
  intro g hard
  rw [Fin.sum_univ_two]
  have no:=hard 0 1 (by decide)
  by_cases x : g 0∈U <;> by_cases y : g 1∈U
  · have ne : col (g 0) ≠ col (g 1) := fun eq => no (ok _ x _ y eq)
    by_cases i : col (g 0)=0
    · have j : col (g 1)≠0:=by omega
      simp [f,x,y,i,j]
    have j : col (g 1)=0:=by omega
    simp [f,x,y,i,j]
  · exact (no (cross _ x _ y)).elim
  · exact (no (Cheap.symm (cross _ y _ x))).elim
  · simp [f,x,y]
#print axioms affine
#print axioms sign
end LongReturns.OrbitFee
