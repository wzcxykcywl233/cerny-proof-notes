import SuffixTarget

/-! Start with an arbitrary actual suffix (it need not return the core)
and erase as many of its selected outputs as their total incoming mass
permits. At exceptional positive sizes release one occupied output
without adding a letter. Every released goal is charged only once. -/
namespace SuffixPrune
open Finset SuffixTarget CoarsePaid
variable {Q A : Type*} [DecidableEq Q]
variable (M : DFA A Q) (R : Finset Q)

def Shrinks (bad : Finset ℕ) (cap U : ℕ) : Prop :=
  ∀ T : Finset Q, T ⊆ R → T.Nonempty → T.card≤cap → T.card∉bad →
    ∃ u : List A, u.length ≤ U ∧ Within M (↑R) u ∧ (pre M R u T).card < T.card

def past (bad : Finset ℕ) (k : ℕ) := bad.filter (fun n => 0<n ∧ n≤k)

theorem past_mono (bad : Finset ℕ) {k t : ℕ} (h : k≤t) : past bad k⊆past bad t := by
  intro n hn
  obtain ⟨mem,pos,bound⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem,pos,bound.trans h⟩

theorem past_strict (bad : Finset ℕ) {k t : ℕ} (h : k<t) (mem : t∈bad) :
    (past bad k).card<(past bad t).card := by
  apply card_lt_card
  apply lt_iff_le_not_ge.mpr
  refine ⟨past_mono bad h.le,?_⟩
  intro back
  have occupied : t∈past bad t := mem_filter.mpr ⟨mem,by omega,le_rfl⟩
  exact (Nat.not_le_of_lt h) (mem_filter.mp (back occupied)).2.2

theorem release (w : List A) (J : Finset Q) {x : Q} (hit : x∈pre M R w J) :
    pre M R w (J.erase (M.evalFrom x w)) ⊂ pre M R w J := by
  apply lt_iff_le_not_ge.mpr
  constructor
  · intro y hy
    obtain ⟨yr,goal⟩ := (mem_pre M R).mp hy
    exact (mem_pre M R).mpr ⟨yr,mem_of_mem_erase goal⟩
  · intro back
    exact (notMem_erase _ _) ((mem_pre M R).mp (back hit)).2

theorem clear (bad : Finset ℕ) (cap U : ℕ) (good : Shrinks M R bad cap U)
    (w : List A) (J : Finset Q) (bound : (pre M R w J).card≤cap) :
    ∃ (u : List A) (K : Finset Q), Within M (↑R) u ∧ K⊆J ∧ pre M R (u++w) K=∅ ∧
      J.card≤K.card+(past bad (pre M R w J).card).card ∧
      u.length+(J.card-K.card)*U≤(pre M R w J).card*U := by
  classical
  by_cases empty : pre M R w J=∅
  · exact ⟨[],J,fun _ hx=>hx,Subset.rfl,by simpa using empty,by omega,by simp⟩
  · have pos := nonempty_iff_ne_empty.mpr empty
    by_cases closed : (pre M R w J).card ∈ bad
    · obtain ⟨x,hx⟩ := pos
      let j := M.evalFrom x w
      have inj : j∈J := ((mem_pre M R).mp hx).2
      have less : (pre M R w (J.erase j)).card < (pre M R w J).card := card_lt_card (release M R w J hx)
      obtain ⟨u,K,ok,sub,done,nre,price⟩ :=
        clear bad cap U good w (J.erase j) (less.le.trans bound)
      have used := past_strict bad less closed
      have ks := card_le_card sub
      have size := card_erase_add_one inj
      have d : J.card-K.card = ((J.erase j).card-K.card)+1 := by omega
      have pay := Nat.mul_le_mul_right U (show (pre M R w (J.erase j)).card+1 ≤ (pre M R w J).card by omega)
      simp only [Nat.add_mul,one_mul] at pay
      refine ⟨u,K,ok,sub.trans (erase_subset _ _),done,by omega,?_⟩
      rw [d,Nat.add_mul,one_mul];omega
    · obtain ⟨g,gl,gok,less⟩ := good _ (filter_subset _ _) pos bound closed
      have size : (pre M R (g++w) J).card < (pre M R w J).card := by
        rw [pre_append M R gok]; exact less
      obtain ⟨u,K,ok,sub,done,nre,price⟩ :=
        clear bad cap U good (g++w) J (size.le.trans bound)
      have spent := Nat.mul_le_mul_right U (show (pre M R (g++w) J).card+1≤(pre M R w J).card by omega)
      simp only [Nat.add_mul,one_mul] at spent
      have lower := card_le_card (past_mono bad size.le)
      exact ⟨u++g,K,within_append ok gok,sub,by simpa [List.append_assoc] using done,by omega,by rw [List.length_append];omega⟩
termination_by (pre M R w J).card

/-- Prune the occupied goals of any physical suffix. The returned rank
estimate can be evaluated by sorting its actual incoming fiber sizes. -/
theorem rank (bad : Finset ℕ) (cap U : ℕ) (good : Shrinks M R bad cap U)
    (w : List A) (J : Finset Q) (occupied : J⊆R.image (fun x=>M.evalFrom x w))
    (bound : (pre M R w J).card≤cap) :
    ∃ u : List A, Within M (↑R) u ∧ u.length≤(pre M R w J).card*U ∧
      (R.image (fun x=>M.evalFrom x (u++w))).card+J.card ≤
        (R.image (fun x=>M.evalFrom x w)).card+(past bad (pre M R w J).card).card := by
  classical
  obtain ⟨u,elim,closed,sub,missing,count,price⟩ := clear M R bad cap U good w J bound
  let old := R.image (fun x=>M.evalFrom x w)
  let current := R.image (fun x=>M.evalFrom x (u++w))
  have into : current⊆old \ elim := by
    intro y hy
    obtain ⟨x,xr,rfl⟩ := mem_image.mp hy
    apply mem_sdiff.mpr
    constructor
    · change M.evalFrom x (u++w)∈R.image _
      rw [DFA.evalFrom_of_append]
      exact mem_image_of_mem _ (closed x xr)
    · intro hit
      have bad : x∈pre M R (u++w) elim := (mem_pre M R).mpr ⟨xr,hit⟩
      simp [missing] at bad
  have small := card_le_card into
  have inner : elim⊆old := sub.trans occupied
  have tot := card_sdiff_add_card_eq_card inner
  refine ⟨u,closed,by omega,?_⟩
  change current.card+J.card≤old.card+(past bad (pre M R w J).card).card
  omega

def multiples (h a : ℕ) := (range (a/h)).image fun j=> (j+1)*h

theorem rank_grid (h U : ℕ) (positive : 0<h) (w : List A) (J : Finset Q)
    (occupied : J⊆R.image (fun x=>M.evalFrom x w))
    (good : ∀ T : Finset Q, T⊆R → T.Nonempty → T.card≤(pre M R w J).card → ¬h∣T.card →
      ∃ u : List A, u.length ≤ U ∧ Within M (↑R) u ∧ (pre M R u T).card<T.card) :
    ∃ u : List A, Within M (↑R) u ∧ u.length≤(pre M R w J).card*U ∧
      (R.image (fun x=>M.evalFrom x (u++w))).card+J.card ≤
        (R.image (fun x=>M.evalFrom x w)).card+((pre M R w J).card/h) := by
  classical
  let a := (pre M R w J).card
  let E := multiples h a
  have shrink : Shrinks M R E a U := by
    intro T sub present bound miss
    apply good T sub present bound
    intro divides
    obtain ⟨k,eq⟩ := divides
    have cardpos := card_pos.mpr present
    have kpos : k≠0 := by intro zero; rw [zero,Nat.mul_zero] at eq;omega
    have lim : k≤a/h := (Nat.le_div_iff_mul_le positive).mpr (by simpa [eq,Nat.mul_comm] using bound)
    apply miss
    change T.card∈(range (a/h)).image _
    exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by
      rw [show k-1+1=k by omega,eq,Nat.mul_comm]⟩
  obtain ⟨u,ok,price,count⟩ := rank M R E a U shrink w J occupied le_rfl
  have few : (past E a).card≤a/h := by
    calc
      (past E a).card ≤ E.card := card_le_card (filter_subset _ _)
      _ ≤ (range (a/h)).card := card_image_le
      _ = a/h := card_range _
  exact ⟨u,ok,price,count.trans (Nat.add_le_add_left few _)⟩

#print axioms clear
#print axioms rank
#print axioms rank_grid
end SuffixPrune
