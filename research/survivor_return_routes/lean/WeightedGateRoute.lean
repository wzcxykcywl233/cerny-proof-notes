import WeightedReverseRoute

/-! A short point-routing menu, a marked return and a menu of exits.
Integer multiplicities implement arbitrary rational menu probabilities. -/
namespace WeightedGateRoute
open Finset WeightedReverseRoute
variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

def balanced (D : Finset Q) (weight : Q → ℕ) (V : Finset (List α)) (p : List α → ℕ) :=
  ∀ S : Finset Q, S ⊆ D →
    ∑ w ∈ V, p w * wt weight (pre M D w S) = (∑ w ∈ V, p w) * wt weight S

theorem equal_of_no_gain (D : Finset Q) (weight : Q → ℕ) (V : Finset (List α))
    (p : List α → ℕ) (hp : ∀ w ∈ V, 0 < p w) (bal : balanced M D weight V p)
    (S : Finset Q) (sub : S ⊆ D)
    (noGain : ¬∃ w ∈ V, wt weight S < wt weight (pre M D w S))
    (v : List α) (hv : v ∈ V) : wt weight (pre M D v S) = wt weight S := by
  classical
  have le (w) (hw : w ∈ V) : wt weight (pre M D w S) ≤ wt weight S := by
    exact Nat.le_of_not_gt (fun bad => noGain ⟨w,hw,bad⟩)
  refine Nat.le_antisymm (le v hv) ?_
  by_contra! less
  have strict : ∑ w ∈ V, p w * wt weight (pre M D w S) <
      ∑ w ∈ V, p w * wt weight S :=
    sum_lt_sum (fun w hw => Nat.mul_le_mul_left _ (le w hw))
      ⟨v,hv,Nat.mul_lt_mul_of_pos_left less (hp v hv)⟩
  rw [bal S sub,←sum_mul] at strict
  exact (lt_irrefl _ strict)

theorem extend (D K : Finset Q) (weight : Q → ℕ) (pos : ∀ x, 0 < weight x)
    (G V : Finset (List α)) (pg pv : List α → ℕ)
    (gpos : ∀ w ∈ G, 0 < pg w) (vpos : ∀ w ∈ V, 0 < pv w)
    (gb : balanced M D weight G pg) (vb : balanced M D weight V pv)
    (B H L : ℕ) (glen : ∀ w ∈ G, w.length ≤ B) (vlen : ∀ w ∈ V, w.length ≤ H)
    (gd : ∀ w ∈ G, closed M D w) (gk : ∀ w ∈ G, closed M K w)
    (vd : ∀ w ∈ V, closed M D w)
    (move : ∀ x ∈ D, ∀ y ∈ D, ∃ w ∈ G, M.evalFrom x w=y)
    (v : List α) (vV : v ∈ V) (j : Q) (jD : j ∈ D) (mark : ∀ x ∈ K, M.evalFrom x v=j)
    (z : Q) (zD : z ∈ D)
    (out : ∀ C : Finset Q, C ⊆ D → z ∉ C →
      ∃ t : List α, t.length ≤ L ∧ wt weight C < wt weight (pre M D t (C∪K)))
    (T : Finset Q) (tD : T ⊆ D) (non : T.Nonempty) (proper : T ≠ D) :
    ∃ w : List α, w.length ≤ L+H+2*B ∧ wt weight T < wt weight (pre M D w T) := by
  classical
  by_cases early : ∃ w ∈ G, wt weight T < wt weight (pre M D w T)
  · obtain ⟨w,hw,gain⟩ := early
    have price := glen w hw
    exact ⟨w,by omega,gain⟩
  obtain ⟨y,hy⟩ := non
  obtain ⟨g,hg,hit⟩ := move j jD y (tD hy)
  let S := pre M D g T
  have Ssub : S ⊆ D := filter_subset _ _
  have Sm : wt weight S=wt weight T :=
    equal_of_no_gain M D weight G pg gpos gb T tD early g hg
  have gprice := glen g hg
  by_cases middle : ∃ w ∈ V, wt weight S < wt weight (pre M D w S)
  · obtain ⟨w,hw,gain⟩ := middle
    have price := vlen w hw
    refine ⟨w++g,by rw [List.length_append]; omega,?_⟩
    rw [pre_append M (vd w hw),←Sm]
    exact gain
  let A := pre M D v S
  have Asub : A ⊆ D := filter_subset _ _
  have Am : wt weight A=wt weight S :=
    equal_of_no_gain M D weight V pv vpos vb S Ssub middle v vV
  have vprice := vlen v vV
  have va : A=pre M D (v++g) T := (pre_append M (vd v vV) T).symm
  by_cases more : ∃ w ∈ G, wt weight A < wt weight (pre M D w A)
  · obtain ⟨w,hw,gain⟩ := more
    have price := glen w hw
    refine ⟨w++(v++g),by simp only [List.length_append]; omega,?_⟩
    rw [pre_append M (gd w hw),←va,←Sm,←Am]
    exact gain
  have ssmall := wt_strict weight pos tD proper
  obtain ⟨a,ad,an⟩ : ∃ a ∈ D, a ∉ A := by
    by_contra! all
    have eq : A=D := Subset.antisymm Asub all
    rw [eq] at Am
    omega
  obtain ⟨h,hh,avoid⟩ := move z zD a ad
  let C := pre M D h A
  have Csub : C ⊆ D := filter_subset _ _
  have Cm : wt weight C=wt weight A :=
    equal_of_no_gain M D weight G pg gpos gb A Asub more h hh
  have missing : z ∉ C := by
    intro hz
    have iz : M.evalFrom z h ∈ A := (mem_filter.mp hz).2
    exact an (avoid ▸ iz)
  obtain ⟨t,tl,moreMass⟩ := out C Csub missing
  have hprice := glen h hh
  let u := h++(v++g)
  have actual : C=pre M D u T := by
    rw [show u=h++(v++g) from rfl,pre_append M (gd h hh),←va]
  have parked : ∀ x ∈ K, M.evalFrom x u ∈ T := by
    intro x hx
    simp only [u,DFA.evalFrom_of_append,mark _ (gk h hh x hx),hit]
    exact hy
  have incl : pre M D t (C∪K) ⊆ pre M D (t++u) T := by
    intro x hx
    obtain ⟨xd,atUnion⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨xd,?_⟩
    rw [DFA.evalFrom_of_append]
    rcases mem_union.mp atUnion with hc | hk
    · rw [actual] at hc
      exact (mem_filter.mp hc).2
    · exact parked _ hk
  refine ⟨t++u,by simp only [u,List.length_append]; omega,?_⟩
  rw [←Sm,←Am,←Cm]
  exact moreMass.trans_le (wt_mono weight incl)

#print axioms extend
end WeightedGateRoute
