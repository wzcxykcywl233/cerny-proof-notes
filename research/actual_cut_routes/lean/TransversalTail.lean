import RankSixBalance
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Pair compression using a short original word and the extremal size of
a graph without a clique as large as its rank. -/
namespace TransversalTail
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

/-- A pair is adjacent when every word within the budget keeps it apart. -/
def hard (M : DFA α Q) (b : ℕ) : SimpleGraph Q where
  Adj x y := ∀ u : List α, u.length ≤ b → M.evalFrom x u ≠ M.evalFrom y u
  symm := ⟨fun _ _ h u hu => (h u hu).symm⟩
  loopless := ⟨fun _ h => (h [] (by simp)) rfl⟩

/-- The exact number of edges of the balanced complete multipartite graph. -/
def extremal (n r : ℕ) : ℕ :=
  (n^2 - (n%r)^2) * (r-1) / (2*r) + (n%r).choose 2

theorem cliqueFree (hs : M.IsSynchronizing) (v : List α) (k : ℕ) (hk : 2 ≤ k)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ k) :
    (hard M (v.length + (Fintype.card Q-k+1))).CliqueFree k := by
  classical
  let V := univ.image (fun q => M.evalFrom q v)
  let proj (q : Q) : V := ⟨M.evalFrom q v,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Surjective proj := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp i.property
    exact ⟨q,Subtype.ext eq⟩
  intro S hS
  have ne (x y : S) (h : x ≠ y) :
      (hard M (v.length+(Fintype.card Q-k+1))).Adj x.val y.val :=
    hS.isClique x.property y.property (fun eq => h (Subtype.ext eq))
  have inj : Function.Injective (fun x : S => proj x.val) := by
    intro x y eq
    by_contra diff
    exact ne x y diff v (by omega) (congrArg Subtype.val eq)
  have exactCard : Fintype.card V=k := by
    have lb := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe,hS.card_eq] at lb
    change V.card ≤ k at hv
    rw [Fintype.card_coe] at lb ⊢
    omega
  let labels : V ≃ S := Fintype.equivOfCardEq (by rw [exactCard,Fintype.card_coe,hS.card_eq])
  obtain ⟨u,ul,bad⟩ := short_fiber_collision M hs proj onto (fun i => (labels i).val) (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  have distinct : labels i ≠ labels j := fun eq => diff (labels.injective eq)
  apply ne _ _ distinct (u++v) (by simp;omega)
  simpa [proj,DFA.evalFrom_of_append] using congrArg Subtype.val eq

/-- For an arbitrary pair pool, at most the Turán number of pairs remain
outside the pool of pairs mergeable by a short original word. -/
theorem pool (hs : M.IsSynchronizing) (v : List α) (k : ℕ) (hk : 2 ≤ k)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ k) :
    ∃ P : Finset (Finset Q), P ⊆ univ.powersetCard 2 ∧
      (Fintype.card Q).choose 2-P.card ≤ extremal (Fintype.card Q) (k-1) ∧
      ∀ S∈P, ∃ u : List α,u.length ≤ v.length+(Fintype.card Q-k+1) ∧
        (S.image (fun q => M.evalFrom q u)).card ≤ 1 := by
  classical
  let b := v.length+(Fintype.card Q-k+1)
  let G := hard M b
  let D := G.edgeFinset.image Sym2.toFinset
  let pairs := (univ : Finset Q).powersetCard 2
  have ds : D ⊆ pairs := by
    intro S h; obtain ⟨edge,he,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset he)⟩
  have cf : G.CliqueFree ((k-1)+1) := by
    rw [show k-1+1=k by omega]
    exact cliqueFree M hs v k hk hv
  have bound : D.card ≤ extremal (Fintype.card Q) (k-1) :=
    card_image_le.trans cf.card_edgeFinset_le
  refine ⟨pairs \ D,sdiff_subset,?_,?_⟩
  · have rem := card_sdiff_of_subset ds
    have all : pairs.card = (Fintype.card Q).choose 2 := by simp [pairs]
    have sm := card_le_card ds
    omega
  · intro S h
    obtain ⟨hp,hd⟩ := mem_sdiff.mp h
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    have nh : ¬ G.Adj x y := by
      intro ha
      apply hd
      apply mem_image.mpr
      exact ⟨Sym2.mk x y,G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩
    change ¬ ∀ u : List α, u.length ≤ b → M.evalFrom x u ≠ M.evalFrom y u at nh
    push Not at nh
    obtain ⟨u,ul,eq⟩ := nh
    exact ⟨u,ul,by simp [eq]⟩

/-- A word in the original alphabet for any given set of at most two points. -/
theorem pair (hs : M.IsSynchronizing) (v : List α) (k : ℕ) (hk : 2 ≤ k)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ k)
    (S : Finset Q) (size : S.card ≤ 2) :
    ∃ u : List α, u.length ≤ v.length+(Fintype.card Q-k+1)+extremal (Fintype.card Q) (k-1) ∧
      (S.image (fun q => M.evalFrom q u)).card ≤ 1 := by
  classical
  obtain ⟨P,hP,pc,fast⟩ := pool M hs v k hk hv
  let A : DFA α (Finset Q) := {step := fun T a => T.image (fun q => M.step q a), start:=S, accept:=∅}
  have ev (T : Finset Q) (u : List α) : A.evalFrom T u=T.image (fun q => M.evalFrom q u) := by
    induction u generalizing T with
    | nil => simp
    | cons a u ih => rw [DFA.evalFrom_cons,ih];simp [A,image_image,Function.comp_def]
  let D := (univ : Finset Q).powersetCard 2 \ P
  obtain ⟨r,z,hr⟩ := hs
  have stop : A.evalFrom S r ∉ D := by
    intro h
    have two := (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    have one : (A.evalFrom S r).card ≤ 1 := by
      rw [ev]
      apply card_le_one.mpr
      rintro _ hx _ hy
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨q',_,rfl⟩ := mem_image.mp hy
      exact (hr q).trans (hr q').symm
    omega
  obtain ⟨t,ht,tl⟩ := short_exit A S D ⟨r,stop⟩
  have len : t.length ≤ extremal (Fintype.card Q) (k-1) := by
    change t.length ≤ ((univ : Finset Q).powersetCard 2 \ P).card at tl
    simpa [card_sdiff_of_subset hP] using tl.trans
      (show ((univ : Finset Q).powersetCard 2 \ P).card ≤ _ by simpa [card_sdiff_of_subset hP] using pc)
  let T := A.evalFrom S t
  have small : T.card ≤ 2 := by dsimp [T]; rw [ev];exact card_image_le.trans size
  by_cases one : T.card ≤ 1
  · exact ⟨t,by omega,ev S t ▸ one⟩
  have inside : T ∈ P := by
    by_contra h
    have two : T.card = 2 := by omega
    apply ht
    change T ∈ (univ : Finset Q).powersetCard 2 \ P
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,h⟩
  obtain ⟨u,ul,rest⟩ := fast _ inside
  refine ⟨t++u,by simp;omega,?_⟩
  simpa [T,ev,image_image,Function.comp_def,DFA.evalFrom_of_append] using rest

theorem five (hs : M.IsSynchronizing) (hn : 6 ≤ Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤
      9*v.length+7*Fintype.card Q-24+(Fintype.card Q-4)+extremal (Fintype.card Q) 4 := by
  obtain ⟨P,sub,pb,fast⟩ := pool M hs v 5 (by decide) hv
  obtain ⟨u,hu,ul⟩ := RankSixBalance.four_of_five M hs hn v hv
  obtain ⟨w,hw,wl⟩ := pair_pool_reset M hs (by omega) u hu P _ sub fast
  change (Fintype.card Q).choose 2-P.card ≤ extremal (Fintype.card Q) 4 at pb
  exact ⟨w,hw,by omega⟩

/-- At 100 states a word of rank at most five and length at most 586
already guarantees a reset of length at most 99². -/
theorem hundred (hs : M.IsSynchronizing) (hn : Fintype.card Q=100) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) (len : v.length ≤ 586) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ 9801 := by
  obtain ⟨w,hw,wl⟩ := five M hs (by omega) v hv
  have x : extremal 100 4=3750 := by decide
  rw [hn,x] at wl
  exact ⟨w,hw,by omega⟩

#print axioms pair
#print axioms hundred
#print axioms cliqueFree
#print axioms pool
#print axioms five
end TransversalTail
