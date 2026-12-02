import WeightedGateRoute

/-! Verify menu balance and the exit condition directly from physical input
columns. Glue the measured one-step route to the global reset bound. -/
namespace WeightedColumns
open Finset WeightedReverseRoute WeightedGateRoute
variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

def col (D : Finset Q) (weight : Q → ℕ) (w : List α) (y : Q) : ℕ :=
  ∑ x ∈ D, if M.evalFrom x w = y then weight x else 0

theorem split_pre (D S : Finset Q) (weight : Q → ℕ) (w : List α) :
    wt weight (pre M D w S) = ∑ y ∈ S, col M D weight w y := by
  classical
  simp only [wt,pre,sum_filter,col]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

theorem mix (D S : Finset Q) (weight : Q → ℕ) (G : Finset (List α)) (p : List α → ℕ) :
    ∑ w ∈ G, p w * wt weight (pre M D w S) =
      ∑ y ∈ S, ∑ w ∈ G, p w * col M D weight w y := by
  simp_rw [split_pre,Finset.mul_sum]
  rw [sum_comm]

theorem balanced_columns (D : Finset Q) (weight : Q → ℕ) (G : Finset (List α))
    (p : List α → ℕ)
    (cols : ∀ y ∈ D, ∑ w ∈ G, p w * col M D weight w y = (∑ w ∈ G,p w)*weight y) :
    balanced M D weight G p := by
  intro S sub
  rw [mix,wt,Finset.mul_sum]
  exact sum_congr rfl (fun y hy => cols y (sub hy))

theorem parts (D K C : Finset Q) (dis : Disjoint D K) (sub : C ⊆ D) (weight : Q → ℕ)
    (t : List α) (covers : ∀ x ∈ D, M.evalFrom x t ∈ D∪K) :
    wt weight (pre M D t (C∪K)) + wt weight (pre M D t (D\C)) = wt weight D := by
  classical
  simp only [wt,pre,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hc : M.evalFrom x t ∈ C
  · simp [hc]
  · rcases mem_union.mp (covers x hx) with hd|hk
    · have nk : M.evalFrom x t ∉ K := fun h => (disjoint_left.mp dis) hd h
      simp [hc,hd,nk]
    · have nd : M.evalFrom x t ∉ D := fun h => (disjoint_left.mp dis) h hk
      simp [hc,hk,nd]

theorem out_columns (D K : Finset Q) (dis : Disjoint D K)
    (weight : Q → ℕ) (E : Finset (List α)) (p : List α → ℕ) (L : ℕ)
    (price : ∀ t ∈ E,t.length≤L) (covers : ∀ t ∈ E, ∀ x ∈ D, M.evalFrom x t ∈ D∪K)
    (cols : ∀ y ∈ D, ∑ t ∈ E, p t * col M D weight t y ≤ (∑ t ∈ E,p t)*weight y)
    (z : Q) (zD : z ∈ D)
    (short : ∑ t ∈ E, p t * col M D weight t z < (∑ t ∈ E,p t)*weight z)
    (C : Finset Q) (sub : C ⊆ D) (missing : z ∉ C) :
    ∃ t : List α, t.length ≤ L ∧ wt weight C < wt weight (pre M D t (C∪K)) := by
  classical
  by_contra! no
  have mass : wt weight (D\C) + wt weight C = wt weight D := by
    exact sum_sdiff sub
  have low (t) (ht : t ∈ E) : wt weight (D\C) ≤ wt weight (pre M D t (D\C)) := by
    have bound := no t (price t ht)
    have eq := parts M D K C dis sub weight t (covers t ht)
    omega
  have lower := sum_le_sum (s:=E) (fun t ht => Nat.mul_le_mul_left (p t) (low t ht))
  rw [←Finset.sum_mul,mix] at lower
  have upper : ∑ y ∈ D\C, ∑ t ∈ E,p t*col M D weight t y <
      ∑ y ∈ D\C, (∑ t ∈ E,p t)*weight y :=
    sum_lt_sum (fun y hy => cols y (mem_sdiff.mp hy).1) ⟨z,mem_sdiff.mpr ⟨zD,missing⟩,short⟩
  rw [←Finset.mul_sum] at upper
  exact (Nat.not_lt_of_ge lower) upper

theorem physical_reset (D K : Finset Q) (dis : Disjoint D K)
    (weight : Q → ℕ) (pos : ∀ x, 0 < weight x)
    (G V E : Finset (List α)) (pg pv pe : List α → ℕ)
    (gpos : ∀ w ∈ G,0<pg w) (vpos : ∀ w ∈ V,0<pv w)
    (gc : ∀ y ∈ D, ∑ w ∈ G, pg w * col M D weight w y = (∑ w ∈ G,pg w)*weight y)
    (vc : ∀ y ∈ D, ∑ w ∈ V, pv w * col M D weight w y = (∑ w ∈ V,pv w)*weight y)
    (ec : ∀ y ∈ D, ∑ w ∈ E, pe w * col M D weight w y ≤ (∑ w ∈ E,pe w)*weight y)
    (B H L : ℕ) (glen : ∀ w ∈ G,w.length≤B) (vlen : ∀ w ∈ V,w.length≤H)
    (elen : ∀ w ∈ E,w.length≤L)
    (gd : ∀ w ∈ G, closed M D w) (gk : ∀ w ∈ G, closed M K w)
    (vd : ∀ w ∈ V, closed M D w) (ed : ∀ w ∈ E,∀ x ∈ D,M.evalFrom x w∈D∪K)
    (move : ∀ x ∈ D,∀ y ∈ D,∃ w ∈ G,M.evalFrom x w=y)
    (v : List α) (vV : v∈V) (j : Q) (jD : j∈D) (mark : ∀ x∈K,M.evalFrom x v=j)
    (z : Q) (zD : z∈D)
    (short : ∑ w ∈ E, pe w * col M D weight w z < (∑ w ∈ E,pe w)*weight z)
    (u : List α) (entry : ∀ x,M.evalFrom x u∈D) (q : Q) (qD : q∈D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ u.length+(remaining D weight {q}).card*(L+H+2*B) :=
  reset M D weight pos _ (extend M D K weight pos G V pg pv gpos vpos
    (balanced_columns M D weight G pg gc) (balanced_columns M D weight V pv vc)
    B H L glen vlen gd gk vd move v vV j jD mark z zD
    (out_columns M D K dis weight E pe L elen ed ec z zD short)) u entry q qD

#print axioms physical_reset
end WeightedColumns
