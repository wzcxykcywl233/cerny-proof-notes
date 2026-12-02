import RankSixBalance

/-! Original-letter realizations of the short return group on a rank-six
image. A single hole can escape a specified kernel pair in at most two moves. -/
namespace SixReturnMotion
open Finset MulAction
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
abbrev I := Fin 6
abbrev Perm := Equiv.Perm I

def generator {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : Set Perm :=
  {p | ∃ s : List α, s.length≤k ∧ ∀ i, c (M.evalFrom (e i) s)=p i}

/-- The short return generators supplied by the original table act transitively
as soon as two disjoint invariant pools would exceed the carrier. -/
theorem full_orbit {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (einj : Function.Injective e) (entry : ∀ q, M.step q a=e (c q))
    (k : ℕ) (size : Fintype.card Q<6+2*k)
    (perm : ∀ s : List α, s.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) s)))
    (x : I) : orbit (Subgroup.closure (generator M e c k)) x=Set.univ := by
  classical
  let A := generator M e c k
  let H := Subgroup.closure A
  let row (s : List α) (i : I) := c (M.evalFrom (e i) s)
  have same (s : List α) (sl : s.length≤k) (i : I) : row s i∈orbit H x ↔ i∈orbit H x := by
    let a := Equiv.ofBijective (row s) (Finite.injective_iff_bijective.mp (perm s sl))
    have ha : a ∈ A := ⟨s,sl,fun _ => rfl⟩
    let g : H := ⟨a,Subgroup.subset_closure ha⟩
    change g • i ∈ orbit H x ↔ i∈orbit H x
    rw [←orbit_eq_iff,←orbit_eq_iff,orbit_smul]
  by_contra proper
  let X := (orbit H x).toFinset
  have mem (i : I) : i∈X ↔ i∈orbit H x := Set.mem_toFinset
  have ne : X.Nonempty := ⟨x,(mem x).mpr (mem_orbit_self _)⟩
  have ne' : Xᶜ.Nonempty := by
    obtain ⟨i,h⟩ : ∃ i : I, i∉orbit H x := by by_contra! all;exact proper (Set.eq_univ_of_forall all)
    exact ⟨i,mem_compl.mpr (fun hi => h ((mem _).mp hi))⟩
  have dis : Disjoint (X.image e) (Xᶜ.image e) := by
    apply disjoint_left.mpr
    intro q hl hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨j,hj,h⟩ := mem_image.mp hr
    exact (mem_compl.mp hj) ((einj h).symm ▸ hi)
  have bound := short_return_cut M reach a (X.image e) (Xᶜ.image e) (ne.image _) (ne'.image _) dis k
    (by
      intro q hq w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      rw [entry]
      exact mem_image.mpr ⟨row w i,(mem _).mpr ((same w hw i).mpr ((mem _).mp hi)),rfl⟩)
    (by
      intro q hq w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      rw [entry]
      exact mem_image.mpr ⟨row w i,mem_compl.mpr (fun h => mem_compl.mp hi
        ((mem i).mpr ((same w hw i).mp ((mem _).mp h)))),rfl⟩)
  rw [card_image_of_injective _ einj,card_image_of_injective _ einj,card_compl,Fintype.card_fin] at bound
  have le : X.card≤6 := by simpa using X.card_le_univ
  omega

def action (A : Set Perm) : DFA A I where
  start := 0
  step i p := p.val i
  accept := Set.univ

theorem positive (A : Set Perm) (g : Subgroup.closure A) :
    ∃ w : List A, ∀ i, (action A).evalFrom i w=g.val i := by
  have member : g.val∈Submonoid.closure A := by rw [←Subgroup.closure_toSubmonoid_of_finite];exact g.property
  generalize he : g.val=b at member ⊢
  clear he g
  induction member using Submonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a,ha⟩],fun _ => rfl⟩
  | one => exact ⟨[],fun _ => rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨s,hs⟩ := ia
    obtain ⟨t,ht⟩ := ib
    exact ⟨t++s,fun _ => by rw [DFA.evalFrom_of_append,ht,hs];rfl⟩

theorem eval_perm (A : Set Perm) (w : List A) : ∃ p : Perm, ∀ i, (action A).evalFrom i w=p i := by
  induction w with
  | nil => exact ⟨1,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨a.val.trans p,fun i => h (a.val i)⟩

theorem raw_word {α Q : Type*} (M : DFA α Q) (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q, M.step q a=e (c q)) (k : ℕ) (w : List (generator M e c k)) :
    ∃ t : List α, t.length≤(k+1)*w.length ∧ ∀ i, M.evalFrom (e i) t=e ((action _).evalFrom i w) := by
  induction w with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨v,vl,h⟩ := b.property
    obtain ⟨t,tl,h'⟩ := ih
    refine ⟨(v++[a])++t,by simp only [List.length_append,List.length_nil,List.length_cons,Nat.mul_succ];omega,?_⟩
    intro i
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    change M.evalFrom (M.step (M.evalFrom (e i) v) a) t=_
    rw [entry,h,h'];rfl

/-- Move the unique missing representative outside a prescribed kernel pair
by at most two positive generating letters. -/
theorem one_hole (A : Set Perm) (holes : Finset I) (hc : holes.card≤2)
    (i : I) (full : orbit (Subgroup.closure A) i=Set.univ) :
    ∃ w : List A, w.length≤2 ∧ (action A).evalFrom i w∉holes := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : I, j∉holes := by
    by_contra! all
    have eq := eq_univ_of_forall all
    simp [eq] at hc
  obtain ⟨g,hg⟩ : j∈orbit (Subgroup.closure A) i := full ▸ Set.mem_univ _
  change g.val i=j at hg
  obtain ⟨v,hv⟩ := positive A g
  obtain ⟨w,out,wl⟩ := short_exit (action A) i holes ⟨v,by rw [hv,hg];exact hj⟩
  exact ⟨w,wl.trans hc,out⟩

#print axioms full_orbit
#print axioms one_hole
end SixReturnMotion
