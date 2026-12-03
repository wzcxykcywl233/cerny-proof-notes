import DepthPools

/-! Each short-return orbit has its own physical point in the same global
distance shell, unless there is only one orbit. Summing charges physical
states at most once. -/
namespace PhysicalOrbitLayers
open Finset SaturatedRows DepthPools

variable {A I Q : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

noncomputable def core : Finset Q := univ.image e
noncomputable def near (j : ℕ) := ball M (core e) j
noncomputable def shell (j : ℕ) := near M e (j+1) \ near M e j

theorem near_iff (q : Q) (j : ℕ) :
    q ∈ near M e j ↔ ∃ (i : I) (u : List A),u.length ≤ j ∧ M.evalFrom (e i) u=q := by
  classical
  rw [near,inside]
  constructor
  · rintro ⟨x,h,u,ul,hu⟩
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact ⟨i,u,ul,hu⟩
  · rintro ⟨i,u,ul,hu⟩
    exact ⟨e i,mem_image_of_mem e (mem_univ i),u,ul,hu⟩

theorem next {j : ℕ} {q : Q} (hq : q ∈ near M e j) (a : A) :
    M.step q a ∈ near M e (j+1) := by
  obtain ⟨i,u,lu,rfl⟩:=(near_iff M e _ _).mp hq
  exact (near_iff M e _ _).mpr ⟨i,u++[a],by simp;omega,by simp [DFA.evalFrom_of_append]⟩

def orbitRel (j : ℕ) (i k : I) : Prop := ∃ u : List A,u.length ≤ j ∧ ret M e c u i=k
abbrev orbit (j : ℕ) := Quotient (Relation.EqvGen.setoid (orbitRel M e c j))
def label (j : ℕ) (i : I) : orbit M e c j := Quotient.mk _ i
omit [Fintype I] [Fintype Q] [DecidableEq Q] in
theorem same {j : ℕ} {u : List A} (hu : u.length ≤ j) (i : I) :
    label M e c j (ret M e c u i)=label M e c j i :=
  Eq.symm (Quotient.sound (Relation.EqvGen.rel _ _ ⟨u,hu,rfl⟩))

/-- One short physical step from the global ball preserves its orbit label. -/
theorem protects {j : ℕ} {q : Q} (hq : q ∈ near M e j) (a : A) :
    label M e c (j+1) (c (M.step q a))=label M e c (j+1) (c q) := by
  obtain ⟨i,u,ul,rfl⟩:=(near_iff M e _ _).mp hq
  have old:=same M e c (j:=j+1) (u:=u) (by omega) i
  have new:=same M e c (j:=j+1) (u:=u++[a]) (by simp;omega) i
  simpa only [ret,row,DFA.evalFrom_of_append,DFA.evalFrom_singleton] using new.trans old.symm

/-- A path whose terminal orbit differs must visit the distance-(j+1)
shell while it is still in its initial orbit. -/
theorem encounter (j : ℕ) (o : orbit M e c (j+1)) (w : List A) :
    ∀ q ∈ near M e j, label M e c (j+1) (c q)=o →
    label M e c (j+1) (c (M.evalFrom q w))≠o →
    ∃ z ∈ shell M e j,label M e c (j+1) (c z)=o := by
  induction w with
  | nil =>
    intro q _ old far
    exact (far old).elim
  | cons a v ih =>
    intro q hq old far
    have stay:=(protects M e c hq a).trans old
    by_cases h : M.step q a ∈ near M e j
    · exact ih _ h stay far
    · exact ⟨_,mem_sdiff.mpr ⟨next M e hq a,h⟩,stay⟩

noncomputable def orbitCount (j : ℕ) := Nat.card (orbit M e c j)

theorem charge (sc : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y) (j : ℕ)
    (many : 1 < orbitCount M e c (j+1)) :
    orbitCount M e c (j+1) ≤ (shell M e j).card := by
  classical
  let O:=orbit M e c (j+1)
  let _ : Fintype O := Fintype.ofFinite O
  let f:=label M e c (j+1)
  have countEq : orbitCount M e c (j+1)=Fintype.card O := by
    apply Nat.card_eq_fintype_card
  have two : Nontrivial O := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have starts (i : I) : e i ∈ near M e j :=
    (near_iff M e _ _).mpr ⟨i,[],by simp,rfl⟩
  have home (i : I) : f (c (e i))=f i := same M e c (u:=[]) (by simp) i
  have onto : Function.Surjective f := Quotient.mk_surjective
  have imageAll : univ ⊆ (shell M e j).image (f ∘ c) := by
    intro o _
    obtain ⟨p,hp⟩:=exists_ne o
    obtain ⟨i,hi⟩:=onto o
    obtain ⟨k,hk⟩:=onto p
    obtain ⟨u,hu⟩:=sc (e i) (e k)
    obtain ⟨z,hz,ho⟩:=encounter M e c j o u _ (starts i) ((home i).trans hi)
      (by rw [hu];change f (c (e k))≠o;rw [home,hk];exact hp)
    exact mem_image.mpr ⟨z,hz,ho⟩
  have bound:=card_le_card imageAll
  rw [card_univ] at bound
  exact countEq.le.trans (bound.trans card_image_le)

theorem syncCharge (hs : M.IsSynchronizing) (j : ℕ) :
    orbitCount M e c (j+1)-1 ≤ (shell M e j).card := by
  classical
  let O:=orbit M e c (j+1)
  let _ : Fintype O:=Fintype.ofFinite O
  let f:=label M e c (j+1)
  have countEq : orbitCount M e c (j+1)=Fintype.card O:=Nat.card_eq_fintype_card
  obtain ⟨w,z,reset⟩:=hs
  have cover : univ ⊆ insert (f (c z)) ((shell M e j).image (f ∘ c)) := by
    intro o _
    by_cases sink : f (c z)=o
    · exact mem_insert.mpr (Or.inl sink.symm)
    · obtain ⟨i,hi⟩: (∃ i,f i=o) := Quotient.mk_surjective o
      have start : e i ∈ near M e j := (near_iff M e _ _).mpr ⟨i,[],by simp,rfl⟩
      have home : f (c (e i))=f i := same M e c (u:=[]) (by simp) i
      obtain ⟨q,hq,ho⟩:=encounter M e c j o w _ start (home.trans hi)
        (by rw [reset];exact sink)
      exact mem_insert_of_mem (mem_image.mpr ⟨q,hq,ho⟩)
  have h:=card_le_card cover
  rw [card_univ] at h
  have a:=card_insert_le (f (c z)) ((shell M e j).image (f ∘ c))
  have b : ((shell M e j).image (f ∘ c)).card≤(shell M e j).card:=card_image_le
  rw [countEq]
  have low : Fintype.card O ≤ (shell M e j).card+1 := h.trans (a.trans (Nat.add_le_add_right b 1))
  omega

theorem sumBudget (shellCost : ∀ j, orbitCount M e c (j+1)-1 ≤ (shell M e j).card)
    (inj : Function.Injective e) (L : ℕ) :
    Fintype.card I + ∑ j ∈ range L,(orbitCount M e c (j+1)-1) ≤ Fintype.card Q := by
  classical
  have base : near M e 0=core e := by
    ext q;rw [near_iff]
    constructor
    · rintro ⟨i,u,le,rfl⟩
      have h : u=[] := List.length_eq_zero_iff.mp (by omega)
      subst u;exact mem_image_of_mem e (mem_univ _)
    · intro mem
      obtain ⟨i,_,rfl⟩:=mem_image.mp mem
      exact ⟨i,[],by simp,rfl⟩
  have bound (k : ℕ) : Fintype.card I + ∑ j ∈ range k,(orbitCount M e c (j+1)-1)
      ≤ (near M e k).card := by
    induction k with
    | zero => simp [base,core,card_image_of_injective _ inj]
    | succ k ih =>
      have sub : near M e k ⊆ near M e (k+1):=DepthPools.mono _ _ (Nat.le_succ _)
      have ns:=card_le_card sub
      have dif : (shell M e k).card=(near M e (k+1)).card-(near M e k).card :=
        card_sdiff_of_subset sub
      have cost:=shellCost k
      rw [sum_range_succ];omega
  exact (bound L).trans (card_le_univ _)

theorem budget (sc : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y)
    (inj : Function.Injective e) (L : ℕ) :
    Fintype.card I + ∑ j ∈ range L,(orbitCount M e c (j+1)-1) ≤ Fintype.card Q := by
  apply sumBudget M e c _ inj L
  intro j
  by_cases h : 1 < orbitCount M e c (j+1)
  · have q:=charge M e c sc j h;omega
  · omega

theorem syncBudget (hs : M.IsSynchronizing) (inj : Function.Injective e) (L : ℕ) :
    Fintype.card I + ∑ j ∈ range L,(orbitCount M e c (j+1)-1) ≤ Fintype.card Q :=
  sumBudget M e c (syncCharge M e c hs) inj L

#print axioms charge
#print axioms budget
#print axioms syncBudget
end PhysicalOrbitLayers
