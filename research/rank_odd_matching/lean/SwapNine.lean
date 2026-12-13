import BadSeven

/-! For regular induced subgraphs obtained by deleting two vertices,
a single exchange prevents the exchanged vertices from coexisting in
any twin-free copy of the same degree. The relation includes loops. -/
namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

def Shape (R : I→I→Prop) (k d : ℕ) (X : Finset I) : Prop :=
  X.card=k ∧ (∀ i∈X,(nbr R X i).card=d) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

theorem sameCount (R : I→I→Prop) (U : Finset I)
    (x y i : I) (hx : x∈U) (hy : y∈U)
    (d : ℕ) (a : (nbr R (U.erase x) i).card=d) (b : (nbr R (U.erase y) i).card=d) :
    R i x ↔ R i y := by
  classical
  have erase (t : I) : nbr R (U.erase t) i=(nbr R U i).erase t := by
    ext v
    simp only [nbr,mem_filter,mem_erase]
    tauto
  have count (t : I) (ht : t∈U) (eq : (nbr R (U.erase t) i).card=d) :
      R i t ↔ (nbr R U i).card=d+1 := by
    rw [erase] at eq
    by_cases yes : R i t
    · have inN : t∈nbr R U i := by simp [nbr,ht,yes]
      have pos := card_pos.mpr (show (nbr R U i).Nonempty from ⟨t,inN⟩)
      rw [card_erase_of_mem inN] at eq
      exact iff_of_true yes (by omega)
    · rw [erase_eq_of_notMem (show t∉nbr R U i by simp [nbr,yes])] at eq
      exact iff_of_false yes (by omega)
  exact (count x hx a).trans (count y hy b).symm

theorem oneDiff (A B : Finset I) (a : I) (sz : A.card=B.card)
    (same : ∀ i,i≠a → (i∈A ↔ i∈B)) : A=B := by
  by_cases h : a∈A
  · exact (eq_of_subset_of_card_le (show B⊆A from fun i hi =>
      if e : i=a then e.symm ▸ h else (same i e).mpr hi) sz.le).symm
  · exact eq_of_subset_of_card_le (show A⊆B from fun i hi =>
      (same i (fun e => h (e ▸ hi))).mp hi) sz.ge

theorem incompatible (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (U : Finset I) (a x y : I) (hx : x∈U.erase a) (hy : y∈U.erase a)
    (ne : x≠y) (left : Shape R k d ((U.erase a).erase x))
    (right : Shape R k d ((U.erase a).erase y))
    (Z : Finset I) (sub : Z⊆U) (bad : Shape R k d Z) (xz : x∈Z) (yz : y∈Z) : False := by
  classical
  have f (i j : I) : R i j ↔ R j i := ⟨sym i j,sym j i⟩
  let N (i : I) := (nbr R Z i).erase i
  have nc (i : I) (hi : i∈Z) : (N i).card=d-1 := by
    unfold N
    rw [card_erase_of_mem (show i∈nbr R Z i by simp [nbr,hi,refl]),bad.2.1 i hi]
  have outside (t : I) (hz : t∈Z) (ha : t≠a) (tx : t≠x) (ty : t≠y) : R x t ↔ R y t := by
    have h : t∈U.erase a:=mem_erase.mpr ⟨ha,sub hz⟩
    exact (f x t).trans ((sameCount R (U.erase a) x y t hx hy d
      (left.2.1 t (mem_erase.mpr ⟨tx,h⟩)) (right.2.1 t (mem_erase.mpr ⟨ty,h⟩))).trans (f t y))
  have equal : nbr R Z x=nbr R Z y ∨ N x=N y := by
    by_cases adj : R x y
    · left
      apply oneDiff _ _ a ((bad.2.1 x xz).trans (bad.2.1 y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [nbr,xz,refl,sym _ _ adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [nbr,yz,refl,adj]
      by_cases tz : t∈Z
      · simp only [nbr,mem_filter,tz,true_and,outside t tz ha tx ty]
      · simp [nbr,tz]
    · right
      apply oneDiff _ _ a ((nc x xz).trans (nc y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [N,nbr,(f y t).not.mpr adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [N,nbr,adj]
      by_cases tz : t∈Z
      · simp only [N,nbr,mem_erase,mem_filter,tz,and_iff_right tx,and_iff_right ty,true_and,outside t tz ha tx ty]
      · simp [N,nbr,tz]
  obtain ⟨t,hz,tx,ty,fail⟩:=bad.2.2 x xz y yz ne
  apply fail
  rcases equal with eq|eq
  · simpa only [nbr,mem_filter,hz,true_and] using (show t∈nbr R Z x ↔ t∈nbr R Z y by rw [eq])
  · simpa only [N,mem_erase,nbr,mem_filter,hz,and_iff_right tx,and_iff_right ty,true_and] using (show t∈N x ↔ t∈N y by rw [eq])

#print axioms incompatible
end LongReturns.Seven56
