import FormalConjecturesForMathlib.Computability.DFA
import Mathlib.Tactic

/-! A forward reset bound from two actual words. One word sends a point out
of the core. A second word returns the parking set to the image of a core
point. The rank of the first application of the return bounds all later uses. -/
namespace ForwardSurvivorBudget
open Finset
variable {α Q : Type*} [DecidableEq Q] (M : DFA α Q)

def img (S : Finset Q) (w : List α) : Finset Q := S.image (fun x => M.evalFrom x w)

theorem img_append (S : Finset Q) (a b : List α) :
    img M S (a++b) = img M (img M S a) b := by
  ext y
  simp [img, DFA.evalFrom_of_append]

theorem lower_if_collision (S : Finset Q) (w : List α)
    {x y : Q} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (same : M.evalFrom x w = M.evalFrom y w) : (img M S w).card < S.card := by
  apply lt_of_le_of_ne card_image_le
  intro eq
  exact hne ((injOn_of_card_image_eq eq) hx hy same)

theorem iterate (D : Finset Q) (B : ℕ)
    (drop : ∀ S : Finset Q, S ⊆ D → 1 < S.card →
      ∃ w : List α, w.length ≤ B ∧ img M S w ⊆ D ∧ (img M S w).card < S.card)
    (k : ℕ) (S : Finset Q) (sub : S ⊆ D) (ne : S.Nonempty) (size : S.card ≤ k+1) :
    ∃ (w : List α) (q : Q), w.length ≤ k*B ∧ ∀ x ∈ S, M.evalFrom x w = q := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨q,hq⟩ := ne
    exact ⟨[],q,by simp,fun _ hx => (card_le_one.mp (by omega : S.card ≤ 1)) _ hx _ hq⟩
  | succ k ih =>
    by_cases small : S.card ≤ k+1
    · obtain ⟨v,q,vl,hit⟩ := ih S sub ne small
      exact ⟨v,q,vl.trans (by rw [Nat.succ_mul]; omega),hit⟩
    obtain ⟨w,wl,wd,less⟩ := drop S sub (by omega)
    have nn : (img M S w).Nonempty := ne.image _
    obtain ⟨v,q,vl,hit⟩ := ih _ wd nn (by omega)
    refine ⟨w++v,q,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      omega
    · intro x hx
      rw [DFA.evalFrom_of_append]
      exact hit _ (mem_image_of_mem _ hx)

theorem compress (D K : Finset Q) (dis : Disjoint D K) (B : ℕ)
    (route : ∀ x ∈ D, ∀ y ∈ D, ∃ g : List α, g.length ≤ B ∧ M.evalFrom x g=y ∧
      (∀ z ∈ D, M.evalFrom z g ∈ D) ∧ (∀ z ∈ K, M.evalFrom z g ∈ K))
    (t b : List α) (send : ∀ x ∈ D, M.evalFrom x t ∈ D ∪ K)
    (z : Q) (zd : z ∈ D) (zk : M.evalFrom z t ∈ K)
    (back : ∀ x ∈ D, M.evalFrom x b ∈ D)
    (j x : Q) (xd : x ∈ D) (joint : M.evalFrom x b=j)
    (park : ∀ y ∈ K, M.evalFrom y b=j)
    (S : Finset Q) (sub : S ⊆ D) (big : 1 < S.card) :
    ∃ w : List α, w.length ≤ 2*B+t.length+b.length ∧
      img M S w ⊆ D ∧ (img M S w).card < S.card := by
  classical
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨g,gl,leaves,gd,_⟩ := route s (sub hs) z zd
  let T := img M S (g++t)
  have covered : T ⊆ D ∪ K := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [DFA.evalFrom_of_append]
    exact send _ (gd _ (sub hi))
  have pk : M.evalFrom z t ∈ T := by
    apply mem_image.mpr
    exact ⟨s,hs,by rw [DFA.evalFrom_of_append,leaves]⟩
  have jD : j ∈ D := joint ▸ back x xd
  by_cases a : ∃ i ∈ T, i ∈ D
  · obtain ⟨i,hi,id⟩ := a
    obtain ⟨h,hl,arrive,hd,hk⟩ := route i id x xd
    let f := h++b
    have maps : img M T f ⊆ D := by
      intro y hy
      obtain ⟨l,ll,rfl⟩ := mem_image.mp hy
      rw [show f=h++b from rfl,DFA.evalFrom_of_append]
      rcases mem_union.mp (covered ll) with ld | lp
      · exact back _ (hd l ld)
      · rw [park _ (hk l lp)]
        exact jD
    have collision : M.evalFrom i f = M.evalFrom (M.evalFrom z t) f := by
      simp only [f,DFA.evalFrom_of_append]
      rw [arrive,joint,park _ (hk _ zk)]
    have smaller := lower_if_collision M T f hi pk
      (fun eq => (disjoint_left.mp dis) id (eq ▸ zk)) collision
    have cap : T.card ≤ S.card := card_image_le
    refine ⟨(g++t)++f,?_,?_,?_⟩
    · simp only [f,List.length_append]
      omega
    · rwa [img_append]
    · rw [img_append]
      exact smaller.trans_le cap
  · have allK : ∀ y ∈ T, y ∈ K := by
      intro y hy
      exact (mem_union.mp (covered hy)).resolve_left (fun yd => a ⟨y,hy,yd⟩)
    have small : img M T b ⊆ {j} := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      simp [park _ (allK i hi)]
    refine ⟨(g++t)++b,?_,?_,?_⟩
    · simp only [List.length_append]; omega
    · rw [img_append]
      exact small.trans (singleton_subset_iff.mpr jD)
    · rw [img_append]
      have bd := card_le_card small
      simp only [card_singleton] at bd
      exact bd.trans_lt big

theorem reset (D K : Finset Q) (dis : Disjoint D K) (B : ℕ)
    (route : ∀ x ∈ D, ∀ y ∈ D, ∃ g : List α, g.length ≤ B ∧ M.evalFrom x g=y ∧
      (∀ z ∈ D, M.evalFrom z g ∈ D) ∧ (∀ z ∈ K, M.evalFrom z g ∈ K))
    (u t b : List α) (entry : ∀ q, M.evalFrom q u ∈ D ∪ K)
    (send : ∀ x ∈ D, M.evalFrom x t ∈ D ∪ K)
    (z : Q) (zd : z ∈ D) (zk : M.evalFrom z t ∈ K)
    (back : ∀ x ∈ D, M.evalFrom x b ∈ D)
    (j x : Q) (xd : x ∈ D) (joint : M.evalFrom x b=j)
    (park : ∀ y ∈ K, M.evalFrom y b=j) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ u.length+b.length+((img M D b).card-1)*(2*B+t.length+b.length) := by
  classical
  let R := img M D b
  have root : j ∈ R := joint ▸ mem_image_of_mem _ xd
  have contained : R ⊆ D := by
    intro y h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact back _ hv
  have pos : 0 < R.card := card_pos.mpr ⟨_,root⟩
  obtain ⟨v,s,vl,hit⟩ := iterate M D _ (compress M D K dis B route t b send z zd zk back j x xd joint park)
    (R.card-1) R contained ⟨_,root⟩ (by omega)
  refine ⟨(u++b)++v,⟨s,?_⟩,?_⟩
  · intro q
    rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    apply hit
    rcases mem_union.mp (entry q) with hd | hk
    · exact mem_image_of_mem _ hd
    · rw [park _ hk]
      exact root
  · simp only [List.length_append]
    dsimp only [R] at vl
    omega

#print axioms reset
end ForwardSurvivorBudget

