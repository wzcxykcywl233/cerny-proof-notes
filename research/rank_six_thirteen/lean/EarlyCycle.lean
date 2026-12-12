import EarlyGraph
/-! Realize any four projected isometries and close the representative exactly once.
The fixed-center argument is the one used in FiveWindow.Pentagon.motion. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive FiveWindow.Pentagon
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
set_option maxHeartbeats 1800000 in
theorem travel (M : DFA α Q) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : K → Q) (c : Q → K) (ei : Function.Injective e) (sur : Function.Surjective c)
    (label : Q → K) (U : Set Q) (ins : ∀ i,e i∈U) (colors : ∀ i,label (e i)=i)
    (iso : ∀ v : List α,v.length≤3 → ∀ i j,radius (c (M.evalFrom (e i) v))
       (c (M.evalFrom (e j) v))=radius i j)
    (carry : ∀ v : List α,v.length≤3 → ∀ x∈U,M.evalFrom x (v++[a])∈U ∧
       label (M.evalFrom x (v++[a]))=c (M.evalFrom (e (label x)) v))
    (s : List α) (sl : s.length≤4) (σ : K → K)
    (isos : ∀ i j,radius (σ i) (σ j)=radius i j)
    (endstep : ∀ x∈U,M.evalFrom x s=e (σ (label x))) (x y : K) :
    ∃ w : List α,w.length≤20 ∧ ∃ p : K→K,p x=y ∧
      (∀ i j,radius (p i) (p j)=radius i j) ∧ ∀ i,M.evalFrom (e i) w=e (p i) := by
  classical
  obtain ⟨z,sz⟩ := onto σ isos y
  let L := {v : List α // v.length≤3}
  let A : DFA L K := {start := x,step := fun i v => c (M.evalFrom (e i) v.val),accept := Set.univ}
  have go : ∃ w : List L,A.evalFrom x w=z := by
    by_contra bad
    let T := univ.filter (fun i : K => ∃ w : List L,A.evalFrom x w=i)
    have non : T.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,[],rfl⟩⟩
    have prop : T≠univ := by
      intro eq
      have hy : z∈T := eq ▸ mem_univ _
      exact bad (mem_filter.mp hy).2
    obtain ⟨u,cu,uniq⟩ := findCenter T non prop
    apply noFixed M 3 (by omega) reach e c ei sur u
    intro v vl
    let p (i : K) := c (M.evalFrom (e i) v)
    have st : T.image p ⊆ T := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,w++[⟨v,vl⟩],by rw [DFA.evalFrom_of_append,hw];rfl⟩
    have ps : Function.Surjective p := onto p (iso v vl)
    have pi := Finite.injective_iff_surjective.mpr ps
    have eq := eq_of_subset_of_card_le st (by rw [card_image_of_injective _ pi])
    have stable (i : K) : p i∈T ↔ i∈T := by
      constructor
      · intro h
        rw [←eq] at h
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact pi he ▸ hj
      · exact fun h => st (mem_image_of_mem _ h)
    have fixed : u=p u := by
      apply uniq
      intro i j
      obtain ⟨a,rfl⟩ := ps i
      obtain ⟨b,rfl⟩ := ps j
      rw [stable,stable]
      have is (i j : I) : radius (p i) (p j)=radius i j := iso v vl i j
      rw [is,is]
      exact cu a b
    intro i
    change radius u (p i)=radius u i
    exact (congrArg (fun q => radius q (p i)) fixed).trans (iso v vl u i)
  let D := univ.erase z
  obtain ⟨v,hv⟩ := go
  obtain ⟨w,hw,wl⟩ := short_exit A x D ⟨v,by simp [D,hv]⟩
  have hit : A.evalFrom x w=z := by simpa [D] using hw
  have small : w.length≤4 := by simpa [D,card_erase_of_mem,K] using wl
  have act (u : List L) : ∃ r : List α,r.length≤4*u.length ∧
      (∀ i j,radius (A.evalFrom i u) (A.evalFrom j u)=radius i j) ∧
      ∀ q∈U,M.evalFrom q r∈U ∧ label (M.evalFrom q r)=A.evalFrom (label q) u := by
    induction u with
    | nil => exact ⟨[],by simp,fun _ _ => rfl,fun _ h => ⟨h,rfl⟩⟩
    | cons b u ih =>
      obtain ⟨r,rl,g,h⟩ := ih
      have bl := b.property
      refine ⟨(b.val++[a])++r,by simp [Nat.mul_succ];omega,?_,?_⟩
      · exact fun i j => (g (A.step i b) (A.step j b)).trans (iso b.val bl i j)
      intro q hq
      obtain ⟨iin,move⟩ := carry b.val bl q hq
      rw [DFA.evalFrom_of_append]
      exact ⟨(h _ iin).1,(h _ iin).2.trans (congrArg (fun k => A.evalFrom k u) move)⟩
  obtain ⟨r,rl,g,h⟩ := act w
  refine ⟨r++s,by simp;omega,fun i => σ (A.evalFrom i w),(congrArg σ hit).trans sz,
    fun i j => (isos _ _).trans (g i j),?_⟩
  intro i
  rw [DFA.evalFrom_of_append,endstep _ (h _ (ins i)).1,(h _ (ins i)).2,colors]
#print axioms travel
end LongReturns.EarlyThirteen

/- Consistency on both possible representatives of the extra color. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive FiveWindow.Pentagon
variable {α Q : Type*}

set_option maxHeartbeats 1600000 in
theorem rows (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q))
    (B : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+8) (e i) (e j)) :
    ∃ (U : Set J) (π : J → K) (P : List α → K → K),
      (∀ i,∃ x∈U,π x=i) ∧
      (∀ v,v.length≤3 → ∀ i j,radius (P v i) (P v j)=radius i j) ∧
      (∀ v,v.length≤3 → ∀ x∈U,c (M.evalFrom (e x) v)∈U ∧
         π (c (M.evalFrom (e x) v))=P v (π x)) := by
  classical
  obtain ⟨f,π,m,left,out,rest,hard,cycle⟩ := project M e B 8 hit fail
  let r (v : List α) (x : J) := c (M.evalFrom (e x) v)
  let P (v : List α) (i : K) := π (r v (f i))
  have raw (v : List α) (x : J) : M.evalFrom (e x) (v++[a])=e (r v x) := by
    simp [r,DFA.evalFrom_of_append,entry]
  have carry (g : K → J) (u : List α) (ul : u.length≤8)
      (act : ∀ i,M.evalFrom (e (f i)) u=e (g i)) :
      ∀ i j,radius (π (g i)) (π (g j))=radius i j := by
    apply metric (fun i => π (g i))
    intro i j h
    apply hard
    rintro ⟨w,wl,z⟩
    apply cycle i j h
    exact ⟨u++w,by simp;omega,by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,z]⟩
  have iso (v : List α) (vl : v.length≤3) :
      ∀ i j,radius (P v i) (P v j)=radius i j :=
    carry _ (v++[a]) (by simp;omega) (fun i => raw _ (f i))
  let U : Set J := {x | x ≠ m ∨ ∃ (v : List α) (i : K), v.length≤3 ∧ r v (f i)=x}
  have mem (i : K) : f i∈U := Or.inl (out i)
  refine ⟨U,π,P,fun i => ⟨f i,mem i,left i⟩,iso,?_⟩
  intro v vl x hx
  change r v x∈U ∧ π (r v x)=P v (π x)
  by_cases xm : x≠m
  · obtain ⟨i,rfl⟩ := rest x xm
    exact ⟨Or.inr ⟨v,i,vl,rfl⟩,by rw [left]⟩
  have ex : x=m := by simpa using xm
  subst x
  have keeps : r v m∈U := by
    by_cases eq : r v m=m
    · rw [eq];exact hx
    exact Or.inl eq
  refine ⟨keeps,?_⟩
  obtain ⟨u,i,ul,hi⟩ := (show ∃ (w : List α) (x : K),w.length≤3 ∧ r w (f x)=m from
    Or.resolve_left hx (not_not.mpr rfl))
  let A (j : K) := π (r v (r u (f j)))
  let D := P v ∘ P u
  have di : Function.Injective D := (Finite.injective_iff_surjective.mpr (onto (P v) (iso v vl))).comp
    (Finite.injective_iff_surjective.mpr (onto (P u) (iso u ul)))
  have ui := Finite.injective_iff_surjective.mpr (onto (P u) (iso u ul))
  have sur : Function.Surjective A := by
    apply onto
    apply carry (fun j => r v (r u (f j))) ((u++[a])++(v++[a])) (by simp;omega)
    intro j
    rw [DFA.evalFrom_of_append,raw,raw]
  have agree (j : K) (ne : j≠i) : A j=D j := by
    have miss : r u (f j)≠m := fun same => ne (ui (congrArg π (same.trans hi.symm)))
    obtain ⟨k,hk⟩ := rest _ miss
    simp only [A,D,Function.comp_apply,P,←hk,left]
  obtain ⟨j,hj⟩ := sur (D i)
  have eq : j=i := by
    by_contra ne
    exact ne (di ((agree j ne).symm.trans hj))
  subst j
  simpa only [A,D,Function.comp_apply,P,hi] using hj

#print axioms rows
end LongReturns.EarlyThirteen
