import PhysicalOrbitLayers

/-! A whole packet of states, following one shortest real exit word,
occupies distinct points of the same global physical distance shell.
Old-block equivalence is allowed in computing reachability, never as
a physical transition of a trajectory. -/
namespace BlockOrbitLayers
open SaturatedRows PhysicalOrbitLayers Finset

variable {A I Q O E D : Type*} [Fintype I] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I)

/-- Edges of the virtual block graph. Changes within an old paid block
cost no physical word in this relation. All other edges are genuine returns. -/
def move (old : I → E) (j : ℕ) (x y : I) : Prop :=
  old x = old y ∨ ∃ u : List A, u.length ≤ j ∧ ret M e c u x = y

abbrev Class (old : I → E) (j : ℕ) :=
  Quotient (Relation.EqvGen.setoid (move M e c old j))

def label (old : I → E) (j : ℕ) (x : I) : Class M e c old j := Quotient.mk _ x

omit [Fintype I] [Fintype Q] [DecidableEq Q] in
theorem paid (old : I → E) (j : ℕ) {x y : I} (h : old x = old y) :
    label M e c old j x = label M e c old j y :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h))

omit [Fintype I] [Fintype Q] [DecidableEq Q] in
theorem cheap (old : I → E) (j : ℕ) {u : List A} (len : u.length ≤ j) (x : I) :
    label M e c old j (ret M e c u x) = label M e c old j x :=
  Eq.symm (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨u,len,rfl⟩)))

omit [Fintype Q] [DecidableEq Q] in
/-- Connectivity with paid changes forces a *single bounded real word*
to leave a proper component. Bijectivity prevents a one-way entrance. -/
theorem exit_of_connected (old : I → E) (orbit : I → O) {o : O} (B : ℕ)
    (oldok : ∀ x y, old x = old y → orbit x = orbit y)
    (connected : ∀ x y, Relation.EqvGen (move M e c old B) x y)
    (perm : ∀ u : List A, u.length ≤ B → Function.Injective (ret M e c u))
    (inside : ∃ x, orbit x = o) (outside : ∃ y, orbit y ≠ o) :
    ∃ (u : List A) (x : I), u.length ≤ B ∧ orbit x=o ∧ orbit (ret M e c u x)≠o := by
  classical
  by_contra! h
  let pool := univ.filter (fun x : I => orbit x=o)
  have equiv (u : List A) (hu : u.length ≤ B) (x : I) :
      orbit (ret M e c u x)=o ↔ orbit x=o := by
    let f := ret M e c u
    have within : pool.image f ⊆ pool := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,h u a hu (mem_filter.mp ha).2⟩
    have eq : pool.image f = pool := eq_of_subset_of_card_le within (by
      rw [card_image_of_injective _ (perm u hu)])
    refine ⟨?_,h u x hu⟩
    intro yes
    have inPool : f x ∈ pool := mem_filter.mpr ⟨mem_univ _,yes⟩
    rw [←eq] at inPool
    obtain ⟨a,ha,im⟩ := mem_image.mp inPool
    exact (perm u hu im) ▸ (mem_filter.mp ha).2
  have follows {x y : I} (z : Relation.EqvGen (move M e c old B) x y) :
      orbit x=o ↔ orbit y=o := by
    induction z with
    | rel x y he =>
      rcases he with oldeq | ⟨u,hu,rfl⟩
      · rw [oldok x y oldeq]
      · exact (equiv u hu x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  obtain ⟨x,hx⟩ := inside
  obtain ⟨y,hy⟩ := outside
  exact hy ((follows (connected x y)).mp hx)

/-- Use the same shortest exit for every state of the selected fine
block. If any prefix endpoint were reached sooner from any representative,
the shorter starting representative would still belong to this component. -/
theorem packet (fine : I → D) (orbit : I → O) (o : O) (B j h : ℕ)
    (closed : ∀ u : List A, u.length ≤ j+1 → ∀ x, orbit (ret M e c u x)=orbit x)
    (home : ∀ x y, fine x=fine y → orbit x=orbit y)
    (together : ∀ u : List A, u.length ≤ B → ∀ x y, fine x=fine y →
      orbit (ret M e c u x)=orbit (ret M e c u y))
    (perm : ∀ u : List A, u.length ≤ B → Function.Injective (ret M e c u))
    (big : ∀ x : I, ∃ k : Fin h ↪ I, ∀ i, fine (k i)=fine x)
    (exitWord : ∃ (u : List A) (x : I), u.length ≤ B ∧ orbit x=o ∧ orbit (ret M e c u x)≠o) :
    ∃ p : Fin h ↪ Q, ∀ i, p i ∈ shell M e j ∧ orbit (c (p i))=o := by
  classical
  let Bad := fun n : ℕ => ∃ (u : List A) (x : I),
    u.length=n ∧ u.length ≤ B ∧ orbit x=o ∧ orbit (ret M e c u x)≠o
  have existsBad : ∃ n,Bad n := by
    obtain ⟨u,x,ub,xo,leaves⟩ := exitWord
    exact ⟨u.length,u,x,rfl,ub,xo,leaves⟩
  obtain ⟨u,x,len,ub,xo,leaves⟩ := Nat.find_spec existsBad
  have minExit (w : List A) (lw : w.length<u.length) (y : I) (yo : orbit y=o) :
      orbit (ret M e c w y)=o := by
    by_contra out
    exact Nat.find_min existsBad (by omega : w.length < Nat.find existsBad) ⟨w,y,rfl,by omega,yo,out⟩
  have uj : j+1 < u.length := by
    by_contra! hj
    exact leaves ((closed u hj x).trans xo)
  let v := u.take (j+1)
  let s := u.drop (j+1)
  have vs : v++s=u := List.take_append_drop _ _
  have lv : v.length = j+1 := by simp [v,List.length_take,show j+1 ≤ u.length by omega]
  have sumlen : v.length+s.length=u.length := by rw [←List.length_append,vs]
  obtain ⟨k,hk⟩ := big x
  let pos := fun i : Fin h => M.evalFrom (e (k i)) v
  have inj : Function.Injective pos := by
    intro i l both
    apply k.injective
    apply perm u ub
    change c (M.evalFrom (e (k i)) u)=c (M.evalFrom (e (k l)) u)
    rw [←vs,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact congrArg (fun q => c (M.evalFrom q s)) both
  refine ⟨⟨pos,inj⟩,?_⟩
  intro i
  change pos i ∈ shell M e j ∧ orbit (c (pos i))=o
  have ki : orbit (k i)=o := (home _ _ (hk i)).trans xo
  have col : orbit (c (pos i))=o := (closed v (by omega) _).trans ki
  refine ⟨mem_sdiff.mpr ⟨(near_iff M e _ _).mpr ⟨k i,v,by omega,rfl⟩,?_⟩,col⟩
  intro earlier
  obtain ⟨y,w,wl,wpos⟩ := (near_iff M e _ _).mp earlier
  have yo : orbit y=o := by
    rw [←closed w (by omega) y]
    change orbit (c (M.evalFrom (e y) w))=o
    rw [wpos,col]
  have short := minExit (w++s) (by rw [List.length_append];omega) y yo
  have sameTarget : ret M e c (w++s) y = ret M e c u (k i) := by
    change c (M.evalFrom (e y) (w++s)) = c (M.evalFrom (e (k i)) u)
    rw [←vs,DFA.evalFrom_of_append,DFA.evalFrom_of_append,wpos]
  rw [sameTarget,together u ub _ _ (hk i)] at short
  exact leaves short

/-- All low-price virtual components occupy disjoint packets in this
shell. The size hypotheses are on old fine fibres themselves. -/
theorem charge (fine : I → D) (old : I → E) (B j h : ℕ)
    (refines : ∀ x y, fine x=fine y → old x=old y)
    (together : ∀ u : List A, u.length ≤ B → ∀ x y, fine x=fine y →
      old (ret M e c u x)=old (ret M e c u y))
    (perm : ∀ u : List A, u.length ≤ B → Function.Injective (ret M e c u))
    (connected : ∀ x y, Relation.EqvGen (move M e c old B) x y)
    (big : ∀ x : I, h ≤ Nat.card {y : I // fine y=fine x})
    (many : 1 < Nat.card (Class M e c old (j+1))) :
    h * Nat.card (Class M e c old (j+1)) ≤ (shell M e j).card := by
  classical
  let C := Class M e c old (j+1)
  let _ : Fintype C := Fintype.ofFinite _
  let orb := label M e c old (j+1)
  have count : Nat.card (Class M e c old (j+1)) = Fintype.card C := Nat.card_eq_fintype_card
  have nt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have packets (o : C) : ∃ p : Fin h ↪ Q, ∀ i, p i ∈ shell M e j ∧ orb (c (p i))=o := by
    obtain ⟨other,neq⟩ := exists_ne o
    have onto : Function.Surjective orb := Quotient.mk_surjective
    obtain ⟨bad,otherEq⟩ := onto other
    have escape := exit_of_connected M e c old orb B (fun _ _ same => paid M e c old (j+1) same) connected perm
      (onto o) ⟨bad,by simpa only [otherEq] using neq⟩
    apply packet M e c fine orb o B j h (fun u hu x => cheap M e c old (j+1) hu x)
      (fun x y same => paid M e c old (j+1) (refines x y same))
      (fun u hu x y same => paid M e c old (j+1) (together u hu x y same)) perm _ escape
    intro x
    let T := {y : I // fine y=fine x}
    let _ : Fintype T := Fintype.ofFinite _
    have enough : Fintype.card (Fin h) ≤ Fintype.card T := by
      simpa [T,Nat.card_eq_fintype_card] using big x
    obtain ⟨k⟩ := (Function.Embedding.nonempty_of_card_le enough)
    exact ⟨k.trans (Function.Embedding.subtype _),fun i => (k i).property⟩
  choose pos inside using packets
  let index : Fin h × C → {q : Q // q ∈ shell M e j} :=
    fun ix => ⟨pos ix.2 ix.1,(inside ix.2 ix.1).1⟩
  have inject : Function.Injective index := by
    rintro ⟨i,o⟩ ⟨k,p⟩ eq
    have same : pos o i = pos p k := congrArg Subtype.val eq
    have eo : o=p := (inside o i).2.symm.trans
      ((congrArg (fun q => orb (c q)) same).trans (inside p k).2)
    subst p
    rw [(pos o).injective same]
  have bound := Fintype.card_le_of_injective index inject
  simpa [count] using bound

#print axioms charge
#print axioms exit_of_connected
#print axioms packet
end BlockOrbitLayers
