import ThirteenFrontier
/-! Single-constraint escape at the three-point stage. The rational span
argument adapts the short fiber collision theorem of @neiam00 in R1.H1.R1.H2.R1.H2.R1. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive
variable {α Q : Type*} [Fintype Q]

theorem breakCount (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → ℚ) (e : Fin 3 → Q) (nz : ∀ q,f q≠0) :
    ∃ v : List α,v.length ≤ Fintype.card Q-1 ∧ (∑ i,f (M.evalFrom (e i) v))≠0 := by
  classical
  let Z : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin 3, LinearMap.proj i
  have Z_apply (g : Fin 3 → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin 3, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let orbit (v : List α) := fun q => f (M.evalFrom q v)
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α), w.length ≤ k ∧ x = orbit w}
  have gen (w : List α) {k} (hw : w.length ≤ k) : orbit w ∈ V k :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, hl, rfl⟩
    exact ⟨w, hl.trans h, rfl⟩
  have dim0 : 1 ≤ Module.finrank ℚ (V 0) := by
    let x : V 0 := ⟨orbit [],gen [] le_rfl⟩
    have pos : x ≠ 0 := fun he => nz (e 0) (congrFun (congrArg Subtype.val he) (e 0))
    letI : Nontrivial (V 0) := ⟨x,0,pos⟩
    exact Module.finrank_pos
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [Fin.sum_univ_three] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  have escape : orbit r ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp only [orbit,hz,Fin.sum_univ_three] at hzero
    exact nz z (by linarith)
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, hl, rfl⟩
        exact gen (a :: w) (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) : orbit w ∈ V j := by
      induction w with
      | nil => exact gen [] (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r))
  have dim (j : ℕ) (hj : j ≤ d) : 1 + j ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q-1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α), w.length ≤ d ∧ orbit w ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hl, rfl⟩
    exact h w hl
  obtain ⟨w, hw, hbad⟩ := witness
  exact ⟨w,hw.trans dlen,fun h => hbad ((memH _).mpr h)⟩

/-- In the presence of an isolated label, a hard triple must contain it once.
A single affine constraint replaces the three-way coloring. -/
theorem triple (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13) (a : α)
    (e : Fin 6 → Q) (c : Q → Fin 6) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q)) (four : PairIn M 4 25) : PairIn M 3 38 := by
  classical
  by_cases alive : ∀ x : Fin 6,∃ y : Fin 6,x≠y ∧ Cheap M 25 (e x) (e y)
  · obtain ⟨p,hp⟩ := SixPalette.colorThree M e ei _ four alive
    have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry p _ hp
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := three t ti
    exact ⟨i,j,ne,w,by simp [n] at wl;omega,h⟩
  push Not at alive
  obtain ⟨x,no⟩ := alive
  let f (q : Q) : ℚ := if c q=x then 2 else -1
  intro t _
  obtain ⟨w,wl,bad⟩ := breakCount M hs f t (by intro q;unfold f;split <;> norm_num)
  let r (i : Fin 3) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin 3) (ne : i≠j) (ed : Cheap M 25 (e (r i)) (e (r j))) : False := by
    obtain ⟨z,zl,eq⟩ := ed
    apply fail
    refine ⟨i,j,ne,(w++[a])++z,by simp;omega,?_⟩
    simp [DFA.evalFrom_of_append,entry];exact eq
  have inj : Function.Injective r := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  by_cases someX : ∃ i,r i=x
  · obtain ⟨i,hi⟩ := someX
    have form (j : Fin 3) : f (M.evalFrom (t j) w) = if j=i then 2 else -1 := by
      change (if r j=x then (2:ℚ) else -1)=_
      simp only [←hi,inj.eq_iff]
    apply bad
    simp only [form]
    exact (by decide +kernel : ∀ i : Fin 3,(∑ j : Fin 3, if j=i then (2:ℚ) else -1)=0) i
  push Not at someX
  let g : Fin 4 → Fin 6 := Fin.cases (motive:=fun _ : Fin 4 => Fin 6) x r
  have gi : Function.Injective g := by
    intro i j
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ l => exact fun h => (someX l h.symm).elim
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h => (someX k h).elim
      | succ l => exact fun h => congrArg Fin.succ (inj h)
  obtain ⟨i,j,ne,ed⟩ := four (e ∘ g) (ei.comp gi)
  have none (i j : Fin 4) (ij : i≠j) (p : Cheap M 25 (e (g i)) (e (g j))) : False := by
    revert j
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun h _ => h rfl
      | succ l => exact fun _ h => no (r l) (someX l).symm h
    | succ k =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun _ h => no (r k) (someX k).symm h.symm
      | succ l => exact fun h => hard k l (fun eq => h (congrArg Fin.succ eq))
  exact none i j ne ed

#print axioms triple
end LongReturns.EarlyThirteen


/- Project a hard five-cycle in the six-label graph, using that the sixth vertex has independent neighbors. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive FiveWindow.Pentagon
abbrev J := Fin 6
abbrev K := Fin 5

private theorem common (N : K → Bool)
    (h : ∀ i j,N i=true → N j=true → adj i j=false) :
    ∃ x,∀ i,N i=true → adj x i=true := by
  revert N
  decide +kernel

private theorem symAdj (i j : K) : adj i j=true → adj j i=true := by
  revert i j;decide

variable {α Q : Type*} (M : DFA α Q) (e : J → Q)

private theorem triangular (B : ℕ) (hit : PairIn M 3 B) (i j k : J) :
    Cheap M B (e i) (e j) ∨ Cheap M B (e i) (e k) ∨ Cheap M B (e j) (e k) := by
  let t : Fin 3 → Q := ![e i,e j,e k]
  have yes : ∃ x y,x≠y ∧ Cheap M B (t x) (t y) := by
    by_cases inj : Function.Injective t
    · exact hit _ inj
    · unfold Function.Injective at inj
      push Not at inj
      obtain ⟨x,y,h,n⟩ := inj
      exact ⟨x,y,n,by rw [h];exact Cheap.refl _ _ _⟩
  obtain ⟨x,y,ne,h⟩ := yes
  by_contra! bad
  obtain ⟨ab,ac,bc⟩ := bad
  fin_cases x <;> fin_cases y <;> first | exact ne rfl | exact ab h | exact ac h | exact bc h | exact ab h.symm | exact ac h.symm | exact bc h.symm

theorem project (B L : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+L) (e i) (e j)) :
    ∃ (f : K → J) (π : J → K) (m : J),
      (∀ i,π (f i)=i) ∧ (∀ i,f i≠m) ∧ (∀ y,y≠m → ∃ i,f i=y) ∧
      (∀ x y,¬Cheap M B (e x) (e y) → adj (π x) (π y)=true) ∧
      (∀ i j,adj i j=true → ¬Cheap M (B+L) (e (f i)) (e (f j))) := by
  classical
  have up : PairIn M 3 (B+L) := by
    intro t ti
    obtain ⟨i,j,ne,w,wl,h⟩ := hit t ti
    exact ⟨i,j,ne,w,by omega,h⟩
  obtain ⟨m,hole⟩ := SixOdd.findHole (fun i j => Cheap M (B+L) (e i) (e j))
    (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) (triangular M e _ up)
    (by rintro ⟨c,hc⟩;exact fail ⟨c,fun i j => hc i j (by omega) (by omega)⟩)
  have block : ¬∃ p : K → Fin 2,∀ i j,p i=p j → Cheap M (B+L) (e (m.succAbove i)) (e (m.succAbove j)) := by
    rintro ⟨p,hp⟩
    let g := Function.invFun m.succAbove
    have gf : Function.LeftInverse g m.succAbove := Function.leftInverse_invFun Fin.succAbove_right_injective
    apply hole
    refine ⟨p ∘ g,?_⟩
    intro i j im jm eq
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq (show i≠m from fun h => im (congrArg Fin.val h))
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq (show j≠m from fun h => jm (congrArg Fin.val h))
    exact hp x y (by simpa only [Function.comp_apply,gf x,gf y] using eq)
  obtain ⟨σ,lo,hi⟩ := FiveWindow.Pentagon.extract M (e ∘ m.succAbove) B L hit block
  let f : K → J := m.succAbove ∘ σ
  have fi : Function.Injective f := Fin.succAbove_right_injective.comp σ.injective
  have out (i : K) : f i≠m := Fin.succAbove_ne m _
  have rest (y : J) (n : y≠m) : ∃ i,f i=y := by
    obtain ⟨i,h⟩ := Fin.exists_succAbove_eq n
    exact ⟨σ.symm i,by simp [f,h]⟩
  let N (i : K) := decide (¬Cheap M B (e m) (e (f i)))
  have ind (i j : K) (a : N i=true) (b : N j=true) : adj i j=false := by
    apply Bool.eq_false_iff.mpr
    intro ij
    rcases triangular M e B hit m (f i) (f j) with h|h|⟨w,wl,h⟩
    · exact of_decide_eq_true a h
    · exact of_decide_eq_true b h
    · exact hi i j ij ⟨w,by omega,h⟩
  obtain ⟨x,hx⟩ := common N ind
  let π (y : J) := if y=m then x else Function.invFun f y
  have left (i : K) : π (f i)=i := by
    simp only [π,if_neg (out i),Function.leftInverse_invFun fi i]
  have extra (i : K) (n : ¬Cheap M B (e m) (e (f i))) : adj (π m) (π (f i))=true := by
    rw [left,show π m=x by simp [π]]
    exact hx _ (decide_eq_true n)
  refine ⟨f,π,m,left,out,rest,?_,hi⟩
  intro u v n
  by_cases um : u=m
  · subst u
    by_cases vm : v=m
    · subst v;exact (n (Cheap.refl _ _ _)).elim
    obtain ⟨j,rfl⟩ := rest _ vm
    exact extra j n
  obtain ⟨i,rfl⟩ := rest _ um
  by_cases vm : v=m
  · subst v;exact symAdj _ _ (extra i (fun h => n h.symm))
  obtain ⟨j,rfl⟩ := rest _ vm
  rw [left,left]
  exact Bool.eq_true_of_not_eq_false (fun h => n (lo i j h))
#print axioms project
end LongReturns.EarlyThirteen
