import TenCoordinates
import TenFirstThree

/-! Apply the three-letter proof through an arbitrary physical chart.
The representative permutation and state bijection preserve both the letters
and the lengths of every collision and reset word. -/
namespace TenChartTransfer
open TenMoves TenCoordinates Finset

theorem reindex {α Q : Type*} (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (f : α) (r : I → Q) (g : Q → I) (entry : ∀ q, M.step q f=r (g q))
    (c : I → I) (shape : c=doubles ∨ c=uneven) (U : Point ≃ Q)
    (L ρ : Equiv.Perm I) (rep : ∀ i, U (reps i)=r (L.symm i))
    (lab : ∀ q, extend c q=L (ρ.symm (g (U q))))
    (short : ∀ (s : List α), s.length≤2 → Function.Injective (fun i => g (M.evalFrom (r i) s)))
    (v : List α) (vl : v.length≤2) (z : α)
    (bad : ¬ Function.Injective (fun i => g (M.evalFrom (r i) (v++[z])))) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤81 := by
  let T := table M U
  let σ := L.symm.trans (ρ.trans L)
  have en (q : Point) : T.step q f = reps (σ (extend c q)) := by
    apply U.injective
    simp [T,table,entry,rep,σ,lab]
  have sy : T.IsSynchronizing := by
    obtain ⟨w,hw⟩ := hs;exact ⟨w,(reset_table M U w).mpr hw⟩
  have strong (a b : Point) : ∃ w : List α, T.evalFrom a w=b := by
    obtain ⟨w,hw⟩ := reach (U a) (U b)
    exact ⟨w,U.injective ((eval_table M U a w).trans hw)⟩
  let J := L.symm.trans ρ
  have oldrow (s : List α) (i : I) : extend c (T.evalFrom (reps (σ i)) s)=
      L (ρ.symm (g (M.evalFrom (r (J i)) s))) := by
    rw [lab,eval_table,rep]
    simp [J,σ]
  have perm_iff (s : List α) :
      Function.Injective (fun i => extend c (T.evalFrom (reps (σ i)) s)) ↔
      Function.Injective (fun i => g (M.evalFrom (r i) s)) := by
    constructor
    · intro good i j h
      have eq : extend c (T.evalFrom (reps (σ (J.symm i))) s)=
          extend c (T.evalFrom (reps (σ (J.symm j))) s) := by simp [oldrow,h]
      exact J.symm.injective (good eq)
    · intro good i j h
      change extend c (T.evalFrom (reps (σ i)) s)=extend c (T.evalFrom (reps (σ j)) s) at h
      rw [oldrow,oldrow] at h
      exact J.injective (good (ρ.symm.injective (L.injective h)))
  obtain ⟨w,hw,hl⟩ := TenFirstThree.canonical T sy strong f c shape σ en
    (fun s sl => (perm_iff s).mpr (short s sl)) v vl z (fun h => bad ((perm_iff _).mp h))
  exact ⟨w,(reset_table M U w).mp hw,hl⟩

#print axioms reindex
end TenChartTransfer
