import CoarsePaid

/-! A backwards extension can skip a missing cardinality without reading
a letter. It enlarges the terminal target by one actual value of the
current suffix. Each skipped cardinality can be charged at most once. -/
namespace SuffixTarget
open Finset CoarsePaid
variable {Q A : Type*} [DecidableEq Q]
variable (M : DFA A Q) (R : Finset Q)

def pre (w : List A) (J : Finset Q) : Finset Q :=
  R.filter (fun x => M.evalFrom x w ∈ J)

theorem mem_pre {w : List A} {J : Finset Q} {x : Q} :
    x ∈ pre M R w J ↔ x∈R ∧ M.evalFrom x w ∈ J := mem_filter

theorem pre_append {v : List A} (ok : Within M (↑R) v) (w : List A) (J : Finset Q) :
    pre M R (v++w) J = pre M R v (pre M R w J) := by
  ext x
  simp only [mem_pre,DFA.evalFrom_of_append]
  exact ⟨fun h => ⟨h.1,ok x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- The same suffix, with a single newly admitted terminal value, has a
strictly larger core preimage. All previous terminal values are retained. -/
theorem add_value (w : List A) (J : Finset Q) {x : Q} (xr : x∈R)
    (missing : x∉pre M R w J) :
    pre M R w J ⊂ pre M R w (insert (M.evalFrom x w) J) ∧
    (insert (M.evalFrom x w) J).card=J.card+1 := by
  have out : M.evalFrom x w ∉ J := fun v => missing ((mem_pre M R).mpr ⟨xr,v⟩)
  constructor
  · apply lt_iff_le_not_ge.mpr
    refine ⟨?_,?_⟩
    · intro y hy
      have h := (mem_pre M R).mp hy
      exact (mem_pre M R).mpr ⟨h.1,mem_insert.mpr (Or.inr h.2)⟩
    · intro back
      exact missing (back ((mem_pre M R).mpr ⟨xr,mem_insert_self ..⟩))
  · exact card_insert_of_notMem out

def remaining (bad : Finset ℕ) (k : ℕ) := bad.filter (fun n => k≤n)

theorem remaining_anti (bad : Finset ℕ) {k t : ℕ} (h : k≤t) :
    remaining bad t ⊆ remaining bad k := by
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,h.trans (mem_filter.mp hn).2⟩

theorem debit (bad : Finset ℕ) {k t : ℕ} (h : k<t) (hk : k∈bad) :
    (remaining bad t).card < (remaining bad k).card := by
  apply card_lt_card
  apply lt_iff_le_not_ge.mpr
  refine ⟨remaining_anti bad h.le,?_⟩
  intro back
  have used : k∈remaining bad k := mem_filter.mpr ⟨hk,le_rfl⟩
  exact (Nat.not_le_of_lt h) ((mem_filter.mp (back used)).2)

/-- A good size admits a genuine prefix of the stated price, preserving
the core and increasing the preimage of the actual set in hand. -/
def Extends (bad : Finset ℕ) (U : ℕ) : Prop :=
  ∀ T : Finset Q, T⊆R → T.Nonempty → T.card<R.card → T.card∉bad →
    ∃ v : List A, v.length≤U ∧ Within M (↑R) v ∧ T.card < (pre M R v T).card

theorem finish (bad : Finset ℕ) (U : ℕ) (good : Extends M R bad U)
    (w : List A) (J : Finset Q) (closed : Within M (↑R) w) (inside : J⊆R)
    (start : (pre M R w J).Nonempty) :
    ∃ (word : List A) (goal : Finset Q),
      Within M (↑R) word ∧ goal⊆R ∧
      word.length ≤ w.length+(R.card-(pre M R w J).card)*U ∧
      goal.card ≤ J.card+(remaining bad (pre M R w J).card).card ∧
      ∀ x∈R,M.evalFrom x word ∈ goal := by
  classical
  let T := pre M R w J
  have sub : T⊆R := filter_subset _ _
  have bound := card_le_card sub
  by_cases full : T=R
  · refine ⟨w,J,closed,inside,by omega,by omega,?_⟩
    intro x hx
    have hit : x∈T := full.symm ▸ hx
    exact ((mem_pre M R).mp hit).2
  · have smaller : T.card<R.card := card_lt_card (lt_of_le_of_ne sub full)
    by_cases unavailable : T.card∈bad
    · obtain ⟨x,xr,missing⟩ : ∃ x∈R,x∉T := by
        by_contra! back
        exact full (Subset.antisymm sub back)
      let widened := insert (M.evalFrom x w) J
      have expand := add_value M R w J xr missing
      have larger : (pre M R w J).card < (pre M R w widened).card := card_lt_card expand.1
      have org : (pre M R w J).card < R.card := smaller
      have terminate : R.card-(pre M R w widened).card < R.card-(pre M R w J).card := by omega
      have keep : widened ⊆ R := insert_subset (closed x xr) inside
      have noempty : (pre M R w widened).Nonempty :=
        ⟨x,(mem_pre M R).mpr ⟨xr,mem_insert_self ..⟩⟩
      obtain ⟨u,J',ok,ss,price,size,endp⟩ := finish bad U good w widened closed keep noempty
      have used := debit bad larger unavailable
      have d : R.card-(pre M R w widened).card ≤ R.card-(pre M R w J).card := by omega
      have pay := Nat.mul_le_mul_right U d
      have wid : widened.card=J.card+1 := expand.2
      refine ⟨u,J',ok,ss,by omega,?_,endp⟩
      change (remaining bad (pre M R w widened).card).card <
        (remaining bad (pre M R w J).card).card at used
      omega
    · obtain ⟨v,vlen,vok,bigger⟩ := good T sub start smaller unavailable
      let newword := v++w
      have current : pre M R newword J = pre M R v T := pre_append M R vok w J
      have grows : (pre M R w J).card < (pre M R newword J).card := current ▸ bigger
      have org : (pre M R w J).card < R.card := smaller
      have terminate : R.card-(pre M R newword J).card < R.card-(pre M R w J).card := by omega
      have pos := card_pos.mpr start
      have nonempty : (pre M R newword J).Nonempty := card_pos.mp (by omega)
      obtain ⟨u,J',ok,ss,price,size,endp⟩ :=
        finish bad U good newword J (within_append vok closed) inside nonempty
      have more : R.card - (pre M R newword J).card + 1 ≤ R.card-(pre M R w J).card := by
        have up : (pre M R newword J).card≤R.card := card_le_card (filter_subset _ _)
        omega
      have pays := Nat.mul_le_mul_right U more
      rw [Nat.add_mul,one_mul] at pays
      have below := card_le_card (remaining_anti bad grows.le)
      have len : newword.length=v.length+w.length := List.length_append
      exact ⟨u,J',ok,ss,by omega,by omega,endp⟩
termination_by R.card-(pre M R w J).card
decreasing_by
  all_goals exact terminate

/-- Reading a word of length at most (r-1)U sends the entire real core
into at most one plus the number of excluded cardinalities. -/
theorem compress (bad : Finset ℕ) (U : ℕ) (good : Extends M R bad U) (has : R.Nonempty) :
    ∃ w : List A, Within M (↑R) w ∧ w.length≤(R.card-1)*U ∧
      (R.image (fun x => M.evalFrom x w)).card≤1+bad.card := by
  classical
  obtain ⟨x,hx⟩ := has
  have exactSet : pre M R [] {x} = {x} := by
    ext y
    simp only [mem_pre,DFA.evalFrom_nil,mem_singleton]
    exact ⟨And.right,fun eq => ⟨eq.symm ▸ hx,eq⟩⟩
  have nonempty : (pre M R [] {x}).Nonempty := exactSet.symm ▸ singleton_nonempty _
  have closed : Within M (↑R) [] := fun _ h => h
  obtain ⟨w,J,ok,_,length,size,allin⟩ :=
    finish M R bad U good [] {x} closed (singleton_subset_iff.mpr hx) nonempty
  have dest : R.image (fun z => M.evalFrom z w) ⊆ J := by
    intro y mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    exact allin _ hz
  have fewer : (remaining bad (pre M R [] {x}).card).card≤bad.card :=
    card_le_card (filter_subset _ _)
  refine ⟨w,ok,by simpa [exactSet] using length,?_⟩
  have count := card_le_card dest
  simp only [card_singleton] at size
  omega

theorem one_missing (k U : ℕ) (good : Extends M R {k} U) (has : R.Nonempty) :
    ∃ w : List A, Within M (↑R) w ∧ w.length≤(R.card-1)*U ∧
      (R.image (fun x => M.evalFrom x w)).card≤2 := by
  simpa using compress M R {k} U good has

#print axioms compress
#print axioms one_missing
#print axioms add_value
#print axioms finish
end SuffixTarget
