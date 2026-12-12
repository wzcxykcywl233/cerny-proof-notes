import WindowClosure

/-! A prime number of labels forces synchronization by the transitive
permutation letters and a single arbitrary singular gate. -/
namespace LongReturns.PrimeGate
open Finset DefectOneConnectivity
variable {γ I : Type*} [Fintype I]

omit [Fintype I] in
theorem regular [DecidableEq I] (D : DFA γ I)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (B : Finset (Finset I))
    (closed : ∀ a,∀ X∈B,X.image (fun i => D.step i a)∈B) :
    ∃ d : ℕ,∀ i : I,(B.filter (fun X => i∈X)).card=d := by
  let c (i : I) := B.filter (fun X => i∈X)
  have mono (i : I) (w : List γ) : (c i).card≤(c (D.evalFrom i w)).card := by
    induction w generalizing i with
    | nil => exact le_rfl
    | cons a w ih =>
      let f := fun i => D.step i a
      have sub : (c i).image (Finset.image f) ⊆ c (f i) := by
        intro Y hY
        obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
        obtain ⟨xB,ix⟩ := mem_filter.mp hX
        exact mem_filter.mpr ⟨closed a X xB,mem_image_of_mem _ ix⟩
      have m := card_le_card sub
      rw [card_image_of_injective _ (Finset.image_injective (perm a))] at m
      exact m.trans (ih _)
  refine ⟨(c D.start).card,fun i => ?_⟩
  obtain ⟨w,hw⟩ := reach i D.start
  obtain ⟨v,hv⟩ := reach D.start i
  exact le_antisymm (hw ▸ mono i w) (hv ▸ mono D.start v)

/-- Every minimum image intersects each fiber of a minimum-rank map once.
Double counting shows that the rank divides the number of labels. -/
theorem sync (D : DFA γ I) (s : I → I)
    (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (reach : ∀ i j,∃ w : List γ,D.evalFrom i w=j)
    (singular : ¬Function.Injective s) (prime : Nat.Prime (Fintype.card I)) :
    (withGate D s).IsSynchronizing := by
  classical
  let M := withGate D s
  let row (w : List (Option γ)) := fun i => M.evalFrom i w
  let F := univ.filter (fun X : Finset I => ∃ w,univ.image (row w)=X)
  have mem (w : List (Option γ)) : univ.image (row w)∈F :=
    mem_filter.mpr ⟨mem_univ _,w,rfl⟩
  obtain ⟨X,hX,least⟩ := F.exists_min_image Finset.card ⟨_,mem []⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp hX).2
  let B := F.filter (fun Y => Y.card=X.card)
  have xb : X∈B := mem_filter.mpr ⟨hX,rfl⟩
  have fits (Y : Finset I) (hy : Y∈B) (w : List (Option γ)) :
      Y.image (row w)∈F := by
    obtain ⟨u,rfl⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
    simpa only [row,image_image,Function.comp_def,DFA.evalFrom_of_append] using mem (u++w)
  have closed (a : γ) (Y : Finset I) (hy : Y∈B) :
      Y.image (fun i => D.step i a)∈B := by
    exact mem_filter.mpr ⟨fits Y hy [some a],
      (card_image_of_injective _ (perm a)).trans (mem_filter.mp hy).2⟩
  obtain ⟨d,uniform⟩ := regular D perm reach B closed
  have count : B.card*X.card=Fintype.card I*d := by
    rw [←Finset.sum_card uniform]
    simpa using (sum_congr (rfl : B=B) (fun Y hy => (mem_filter.mp hy).2)).symm
  let z := row v D.start
  let T := univ.filter (fun i => row v i=z)
  have meet (Y : Finset I) (hy : Y∈B) : (T∩Y).card=1 := by
    have sub : Y.image (row v) ⊆ X := by
      rw [←hv]
      exact image_subset_image (subset_univ _)
    have eq : Y.image (row v)=X := eq_of_subset_of_card_le sub (least _ (fits _ hy v))
    have inj := injOn_of_card_image_eq (show (Y.image (row v)).card=Y.card by
      rw [eq,(mem_filter.mp hy).2])
    have zX : z∈X := hv ▸ mem_image_of_mem _ (mem_univ D.start)
    obtain ⟨x,hx,fx⟩ := mem_image.mp (show z∈Y.image (row v) from eq ▸ zX)
    have sing : T∩Y={x} := by
      ext y
      rw [mem_inter,mem_singleton]
      exact ⟨fun h => inj h.2 hx (((mem_filter.mp h.1).2).trans fx.symm),
        fun h => h.symm ▸ (show x∈T ∧ x∈Y from ⟨mem_filter.mpr ⟨mem_univ _,fx⟩,hx⟩)⟩
    rw [sing,card_singleton]
  have countT : B.card=T.card*d := by
    rw [←Finset.sum_card_inter (s:=T) (fun i _ => uniform i)]
    simpa using (sum_congr (rfl : B=B) meet).symm
  have dp : 0<d := by
    have pos := card_pos.mpr (show B.Nonempty from ⟨X,xb⟩)
    by_contra! small
    rw [show d=0 by omega,Nat.mul_zero] at countT
    omega
  have dvd : X.card ∣ Fintype.card I := by
    refine ⟨T.card,Nat.eq_of_mul_eq_mul_right dp ?_⟩
    rw [←count,countT]
    ring
  have one : X.card=1 := (prime.eq_one_or_self_of_dvd _ dvd).resolve_right (by
    intro full
    have low : X.card≤(univ.image s).card := least _ (mem [none])
    have eq : (univ.image s).card=(univ : Finset I).card :=
      le_antisymm card_image_le (by rw [card_univ,←full];exact low)
    exact singular (by simpa [Set.injOn_univ] using (card_image_iff.mp eq)))
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  refine ⟨v,x,fun i => ?_⟩
  have h : row v i∈X := hv ▸ mem_image_of_mem _ (mem_univ i)
  rw [hx] at h
  exact mem_singleton.mp h

#print axioms sync
end LongReturns.PrimeGate
