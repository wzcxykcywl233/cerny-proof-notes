import TenFiberLift
import CoprimeOrbits

/-! A positive, costed word for two simultaneous representative motions. -/
namespace CernyOrbitWords
open MulAction Finset
abbrev I := Fin 5
abbrev Perm := Equiv.Perm I

private def pairDFA (A : Set Perm) (start : I × I) : DFA A (I × I) where
  start := start
  step := fun q p => (p.val q.1,p.val q.2)
  accept := Set.univ

private theorem positive_word (A : Set Perm) (start : I × I) (g : Subgroup.closure A) :
    ∃ w : List A, ∀ q : I × I, (pairDFA A start).evalFrom q w=(g.val q.1,g.val q.2) := by
  have hg : g.val ∈ Submonoid.closure A := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact g.property
  generalize he : g.val = z at hg ⊢
  clear he g
  induction hg using Submonoid.closure_induction with
  | mem p hp => exact ⟨[⟨p,hp⟩],fun _ => rfl⟩
  | one => exact ⟨[],fun _ => rfl⟩
  | mul p r _ _ ip ir =>
    obtain ⟨u,hu⟩ := ip
    obtain ⟨v,hv⟩ := ir
    exact ⟨v++u,fun q => by rw [DFA.evalFrom_of_append,hv,hu]; rfl⟩

/-- A single cheap merging word for a cross pair can be pulled back to every
cross pair of coprime point-orbits. The cost uses the size of the Cartesian
rectangle rather than the order or diameter of the permutation group. -/
theorem cross_words {α Q : Type*} (M : DFA α Q) (e : I → Q)
    (A : Set Perm) (raw : ∀ a : A, ∃ w : List α, w.length≤3 ∧ ∀ i, M.evalFrom (e i) w=e (a.val i))
    (x y : I) (u : List α) (ul : u.length≤4) (hit : M.evalFrom (e x) u=M.evalFrom (e y) u)
    (cop : (Nat.card (orbit (Subgroup.closure A) x)).Coprime (Nat.card (orbit (Subgroup.closure A) y)))
    (i : I) (hi : i ∈ orbit (Subgroup.closure A) x) (j : I) (hj : j ∈ orbit (Subgroup.closure A) y) :
    ∃ w : List α, M.evalFrom (e i) w=M.evalFrom (e j) w ∧
      w.length ≤ 3*(Nat.card (orbit (Subgroup.closure A) x)*Nat.card (orbit (Subgroup.closure A) y)-1)+4 := by
  classical
  let H := Subgroup.closure A
  let X := (orbit H x).toFinset
  let Y := (orbit H y).toFinset
  let D := (X ×ˢ Y).erase (x,y)
  let B := pairDFA A (i,j)
  obtain ⟨g,hx,hy⟩ := CernyCoprimeOrbits.simultaneous (G:=H) x y cop i hi j hj
  obtain ⟨v,hv⟩ := positive_word A (i,j) g⁻¹
  have gx : g.val x = i := hx
  have gy : g.val y = j := hy
  have reach : B.evalFrom (i,j) v=(x,y) := by
    rw [hv]
    exact Prod.ext (g.val.symm_apply_eq.mpr gx.symm) (g.val.symm_apply_eq.mpr gy.symm)
  obtain ⟨s,out,len⟩ := OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3.short_exit
    B (i,j) D ⟨v,by simp [reach,D]⟩
  have stay (w : List A) (p : I × I) (h1 : p.1∈orbit H x) (h2 : p.2∈orbit H y) :
      B.evalFrom p w ∈ X ×ˢ Y := by
    induction w generalizing p with
    | nil => exact mem_product.mpr ⟨Set.mem_toFinset.mpr h1,Set.mem_toFinset.mpr h2⟩
    | cons a rest ih =>
      let a' : H := ⟨a.val,Subgroup.subset_closure a.property⟩
      obtain ⟨b,hb⟩ := h1
      obtain ⟨c,hc⟩ := h2
      apply ih (B.step p a)
      · exact ⟨a'*b, by change (a'*b) • x = _; change b • x=p.1 at hb; rw [mul_smul,hb]; rfl⟩
      · exact ⟨a'*c, by change (a'*c) • y = _; change c • y=p.2 at hc; rw [mul_smul,hc]; rfl⟩
  have dest : B.evalFrom (i,j) s=(x,y) := by
    by_contra h
    exact out (mem_erase.mpr ⟨h,stay s (i,j) hi hj⟩)
  have lift (v : List A) (p : I × I) : ∃ w : List α, w.length≤3*v.length ∧
      M.evalFrom (e p.1) w=e (B.evalFrom p v).1 ∧ M.evalFrom (e p.2) w=e (B.evalFrom p v).2 := by
    induction v generalizing p with
    | nil => exact ⟨[],by simp,rfl,rfl⟩
    | cons a rest ih =>
      obtain ⟨s,sl,sr⟩ := raw a
      obtain ⟨w,wl,wx,wy⟩ := ih (B.step p a)
      refine ⟨s++w,by simp only [List.length_append,List.length_cons,Nat.mul_succ];omega,?_,?_⟩
      · simp only [DFA.evalFrom_of_append,sr,DFA.evalFrom_cons]; exact wx
      · simp only [DFA.evalFrom_of_append,sr,DFA.evalFrom_cons]; exact wy
  have base : (x,y)∈X ×ˢ Y := mem_product.mpr ⟨Set.mem_toFinset.mpr (mem_orbit_self _),Set.mem_toFinset.mpr (mem_orbit_self _)⟩
  have lx : X.card = Nat.card (orbit H x) := by simp [X,Nat.card_eq_fintype_card]
  have ly : Y.card = Nat.card (orbit H y) := by simp [Y,Nat.card_eq_fintype_card]
  change s.length ≤ ((X ×ˢ Y).erase (x,y)).card at len
  rw [card_erase_of_mem base,card_product,lx,ly] at len
  obtain ⟨w,wl,wx,wy⟩ := lift s (i,j)
  rw [dest] at wx wy
  exact ⟨w++u,by simpa only [DFA.evalFrom_of_append,wx,wy] using hit,
    by simp only [List.length_append]; change w.length+u.length≤3*(Nat.card (orbit H x)*Nat.card (orbit H y)-1)+4;omega⟩

#print axioms cross_words
end CernyOrbitWords
