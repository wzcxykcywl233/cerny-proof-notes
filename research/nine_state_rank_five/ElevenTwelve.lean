import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Glue the physical 11/12-state rank-five entrance to a five-point weighted lemma. -/
namespace CernyElevenTwelve
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- Only the standalone finite five-point assertion is supplied. -/
def WeightedFiveInput {α Q : Type*} (M : DFA α Q) : Prop :=
  ∀ (e : Fin 5 → Q) (G : Finset (Fin 5 → Fin 5)),
    (∀ p ∈ G, Function.Injective p) →
    (∀ p ∈ G, ∃ t : List α, t.length≤5 ∧ ∀ i, M.evalFrom (e i) t=e (p i)) →
    (∀ X : Finset (Fin 5), X.Nonempty → X ≠ univ →
      ¬ ∀ p ∈ G, ∀ i ∈ X, p i ∈ X) →
    ∀ (s : Fin 5 → Fin 5) (z : List α), (¬ Function.Injective s) →
    (∀ i, M.evalFrom (e i) z=e (s i)) →
    ∃ w : List α, ∃ q : Q, (∀ i, M.evalFrom (e i) w=q) ∧ w.length≤60+4*z.length

theorem strong_eleven_twelve {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (ha : (univ.image (fun q => M.step q a)).card=5)
    (n : Fintype.card Q=11 ∨ Fintype.card Q=12) (five : WeightedFiveInput M) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(if Fintype.card Q=11 then 98 else 110) := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact ha)
  let e (i : Fin 5) : Q := (ix.symm i).val
  let c (q : Q) : Fin 5 := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have inj : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    refine ⟨q,?_⟩
    apply inj
    exact (entry q).symm.trans eq
  let row (v : List α) (i : Fin 5) := c (M.evalFrom (e i) v)
  by_cases allperm : ∀ v : List α, v.length≤4 → Function.Injective (row v)
  · let G : Finset (Fin 5 → Fin 5) :=
      univ.filter (fun p => ∃ v : List α, v.length≤4 ∧ row v=p)
    have gen (v : List α) (hv : v.length≤4) : row v∈G :=
      mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩
    have choose_row (p) (hp : p∈G) := (mem_filter.mp hp).2
    have perms (p) (hp : p∈G) : Function.Injective p := by
      obtain ⟨v,hv,rfl⟩ := choose_row p hp; exact allperm v hv
    have raw (p) (hp : p∈G) : ∃ t : List α, t.length≤5 ∧ ∀ i, M.evalFrom (e i) t=e (p i) := by
      obtain ⟨v,hv,rfl⟩ := choose_row p hp
      exact ⟨v++[a],by simp;omega,fun i => by simpa [DFA.evalFrom_of_append,row] using entry (M.evalFrom (e i) v)⟩
    have closed : ∀ X : Finset (Fin 5), X.Nonempty → X ≠ univ →
        ¬ ∀ p ∈ G, ∀ i ∈ X, p i ∈ X := by
      intro X ne proper stays
      have ne' : Xᶜ.Nonempty := by
        by_contra! h
        apply proper
        simpa using congrArg (fun s : Finset (Fin 5) => sᶜ) h
      have both (p) (hp : p∈G) (i) (hi : i∈Xᶜ) : p i∈Xᶜ := by
        have sub : X.image p ⊆ X := image_subset_iff.mpr (stays p hp)
        have eq : X.image p=X := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (perms p hp)])
        apply mem_compl.mpr
        intro h
        have hh : p i ∈ X.image p := by rw [eq]; exact h
        obtain ⟨j,hj,hit⟩ := mem_image.mp hh
        exact (mem_compl.mp hi) ((perms p hp hit) ▸ hj)
      have d : Disjoint (X.image e) (Xᶜ.image e) := by
        apply disjoint_left.mpr
        intro q hl hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
        obtain ⟨j,hj,h⟩ := mem_image.mp hr
        exact (mem_compl.mp hj) ((inj h).symm ▸ hi)
      have ball := short_return_cut M reach a (X.image e) (Xᶜ.image e)
        (ne.image _) (ne'.image _) d 4
        (by
          intro x hx w hw
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          rw [entry]
          exact mem_image.mpr ⟨row w i,stays _ (gen w hw) i hi,rfl⟩)
        (by
          intro x hx w hw
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          rw [entry]
          exact mem_image.mpr ⟨row w i,both _ (gen w hw) i hi,rfl⟩)
      rw [card_image_of_injective _ inj,card_image_of_injective _ inj,card_compl,Fintype.card_fin] at ball
      have le : X.card ≤ 5 := by simpa using X.card_le_univ
      omega
    obtain ⟨v,hv,bad⟩ := short_fiber_collision M hs c onto e (by decide)
    obtain ⟨w,q,hw,hl⟩ := five e G perms raw closed (row v) (v++[a]) bad
      (fun i => by simpa [DFA.evalFrom_of_append,row] using entry (M.evalFrom (e i) v))
    refine ⟨a::w,⟨q,fun x => by simpa [DFA.evalFrom_cons,entry] using hw (c x)⟩,?_⟩
    simp only [List.length_append,List.length_singleton] at hl
    simp only [Fintype.card_fin] at hv
    simp only [List.length_cons]
    split <;> omega
  · push Not at allperm
    obtain ⟨v,hv,bad⟩ := allperm
    let w := a :: (v ++ [a])
    have small : (univ.image (row v)).card ≤ 4 := by
      have le := (univ.image (row v)).card_le_univ
      by_contra! big
      have eq : (univ.image (row v)).card = (univ : Finset (Fin 5)).card := by
        simp at le ⊢;omega
      exact bad (by simpa [Set.injOn_univ] using (card_image_iff.mp eq))
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ (univ.image (row v)).image e := by
      intro q hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨row v (c x),mem_image.mpr ⟨c x,mem_univ _,rfl⟩, by
          simp [w,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,row]⟩
    have rank := (card_le_card sub).trans ((card_image_le).trans small)
    apply small_short_entrance M hs a (by omega) w rank
    have cost : w.length≤6 := by simp [w];omega
    rcases n with h|h
    · simp [h,cost]
    · simp [h,cost]

#print axioms strong_eleven_twelve
end CernyElevenTwelve
namespace CernyElevenTwelve
open Finset

/-- Match the permutation-group form of the finite check to raw return rows. -/
theorem weighted_of_boolean {α Q : Type*} (M : DFA α Q)
    (verified : ∀ (e : Fin 5 → Q) (A : Equiv.Perm (Fin 5) → Prop),
      (∀ c : Fin 5 → Bool, (∃ x, c x=true) → (∃ y,c y=false) →
          ∃ p, A p ∧ ∃ x,c x=true ∧ c (p x)=false) →
      (∀ p, A p → ∃ t : List α, t.length≤5 ∧ ∀ i,M.evalFrom (e i) t=e (p i)) →
      ∀ (z : List α) (s : Fin 5 → Fin 5), (∀ i, M.evalFrom (e i) z=e (s i)) →
        (¬ Function.Injective s) →
        ∃ (v : List α) (q : Q), (∀ i,M.evalFrom (e i) v=q) ∧ v.length≤12*5+4*z.length) :
    WeightedFiveInput M := by
  classical
  intro e G inj raw closed s z bad action
  let A (p : Equiv.Perm (Fin 5)) := (fun i => p i) ∈ G
  apply verified e A ?_ (fun p hp => raw _ hp) z s action bad
  intro c ht hf
  let X := univ.filter (fun i => c i=true)
  have hm (i) : i∈X ↔ c i=true := by simp [X]
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hf
  have hn : X ≠ univ := by
    intro eq
    have h : y∈X := eq ▸ mem_univ y
    rw [(hm y).mp h] at hy
    contradiction
  have must := closed X ⟨x,(hm x).mpr hx⟩ hn
  push Not at must
  obtain ⟨p,hp,i,hi,out⟩ := must
  let perm := Equiv.ofBijective p (Finite.injective_iff_bijective.mp (inj p hp))
  exact ⟨perm,hp,i,(hm i).mp hi,by
    change c (p i)=false
    cases h : c (p i) with
    | false => rfl
    | true => exact False.elim (out ((hm _).mpr h))⟩

end CernyElevenTwelve
namespace CernyElevenTwelve
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem strong_eleven_twelve_le {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (reach : ∀ x y, ∃ w : List α, M.evalFrom x w=y)
    (a : α) (ha : (univ.image (fun q => M.step q a)).card≤5)
    (n : Fintype.card Q=11 ∨ Fintype.card Q=12) (five : WeightedFiveInput M) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length≤(if Fintype.card Q=11 then 98 else 110) := by
  by_cases eq : (univ.image (fun q => M.step q a)).card=5
  · exact strong_eleven_twelve M hs reach a eq n five
  · have small : (univ.image (fun q => M.evalFrom q [a])).card≤4 := by
      simpa using (show (univ.image (fun q => M.step q a)).card≤4 by omega)
    apply small_short_entrance M hs a ha [a] small
    rcases n with h|h <;> simp [h]

#print axioms strong_eleven_twelve_le
end CernyElevenTwelve
