import WindowClosure

/-! Short physical returns as a weighted DFA on arbitrary finite labels. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q I : Type*}

abbrev Letter (α : Type*) (k : ℕ) := {u : List α // u.length ≤ k}

def action (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : DFA (Letter α k) I where
  start := c M.start
  step i u := c (M.evalFrom (e i) u.val)
  accept := Set.univ

/-- An injective short return maps a closed finite set onto itself. -/
theorem reflect (M : DFA α Q) (e : I → Q) (c : Q → I)
    (l k : ℕ) (lk : l≤k)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X : Finset I) (st : Stable (action M e c k) (fun u => u.val.length≤l) X)
    (u : List α) (ul : u.length≤l) (i : I) : ret M e c u i∈X ↔ i∈X := by
  classical
  have sub : X.image (ret M e c u) ⊆ X :=
    image_subset_iff.mpr (fun t h => st t h ⟨u,ul.trans lk⟩ ul)
  have eq : X.image (ret M e c u)=X :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (perm u ul)])
  constructor
  · intro h
    rw [←eq] at h
    obtain ⟨t,ht,hit⟩ := mem_image.mp h
    exact (perm u ul hit) ▸ ht
  · exact fun h => sub (mem_image_of_mem _ h)

variable [Fintype Q] [Fintype I]

/-- A proper orbit and its complement would each need k extra physical states. -/
theorem full (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (k : ℕ) (size : Fintype.card Q < Fintype.card I+2*k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u)) :
    ∀ i j : I, ∃ w : List (Letter α k), (action M e c k).evalFrom i w=j := by
  classical
  intro i j
  by_contra miss
  let D := action M e c k
  let X := univ.filter (fun t : I => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have xj : j∉X := fun h => miss (mem_filter.mp h).2
  have st : Stable D (fun u => u.val.length≤k) X := by
    intro x hx u _
    obtain ⟨w,rfl⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,w++[u],by rw [DFA.evalFrom_of_append];rfl⟩
  have keep := reflect M e c k k le_rfl perm X st
  have ei : Function.Injective e := fun _ _ h =>
    perm [] (by simp) (congrArg c h)
  let U := univ.filter (fun q => c q∈X)
  have mem (q : Q) : q∈U ↔ c q∈X := by simp [U]
  have pos : e i∈U := (mem _).mpr ((keep [] (by simp) i).mpr xi)
  have neg : e j∉U := fun h => xj ((keep [] (by simp) j).mp ((mem _).mp h))
  have left := short_ball M reach (X.image e) U ⟨e i,mem_image_of_mem _ xi⟩
    (fun eq => neg (eq ▸ mem_univ _)) k (by
      intro q hq u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      exact (mem _).mpr ((keep u hu t).mpr ht))
  have right := short_ball M reach (Xᶜ.image e) Uᶜ ⟨e j,mem_image_of_mem _ (mem_compl.mpr xj)⟩
    (fun eq => mem_compl.mp (show e i∈Uᶜ from eq ▸ mem_univ _) pos) k (by
      intro q hq u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      exact mem_compl.mpr (fun h => mem_compl.mp ht ((keep u hu t).mp ((mem _).mp h))))
  rw [card_image_of_injective _ ei] at left
  rw [card_image_of_injective _ ei,card_compl,card_compl] at right
  have := U.card_le_univ
  omega

/-- Two nested proper closed sets would give three nonempty invariant colors. -/
theorem noChain (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (l k D : ℕ) (lk : l≤k) (kd : k≤D)
    (money : Fintype.card Q-Fintype.card I < D+l)
    (perm : ∀ u : List α,u.length≤D → Function.Injective (ret M e c u))
    (late : ∃ u : List α,¬ Function.Injective (ret M e c u)) :
    ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action M e c k) (fun u => u.val.length≤l) X →
      Stable (action M e c k) (fun u => u.val.length≤l) Y → False := by
  classical
  intro X Y xn xy yp sx sy
  have p (w : List α) (wl : w.length≤l) := perm w (wl.trans (lk.trans kd))
  have xu := reflect M e c l k lk p X sx
  have yu := reflect M e c l k lk p Y sy
  let g : I → Fin 3 := fun i => if i∈X then 0 else if i∈Y then 1 else 2
  have sur : Function.Surjective g := by
    obtain ⟨x,hx⟩ := xn
    obtain ⟨y,hyY,hyX⟩ := not_subset.mp xy.2
    obtain ⟨z,hz⟩ : ∃ z,z∉Y := by by_contra! nh; exact yp (eq_univ_of_forall nh)
    intro b
    fin_cases b
    · exact ⟨x,by simp [g,hx]⟩
    · exact ⟨y,by simp [g,hyX,hyY]⟩
    · have nz : z∉X := fun h => hz (xy.1 h)
      exact ⟨z,by simp [g,nz,hz]⟩
  have st (w : List α) (wl : w.length≤l) (i : I) : g (ret M e c w i)=g i := by
    simp [g,xu w wl i,yu w wl i]
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp)) i
    exact ⟨e j,hj⟩
  have b := LateFrontier.bound M e c g reach onto sur l D (lk.trans kd) perm late st
  omega

theorem growth (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (l k D : ℕ) (lk : l≤k) (kd : k≤D)
    (size : Fintype.card Q < Fintype.card I+2*k)
    (money : Fintype.card Q-Fintype.card I < D+l)
    (perm : ∀ u : List α,u.length≤D → Function.Injective (ret M e c u))
    (late : ∃ u : List α,¬ Function.Injective (ret M e c u)) (m : ℕ) :
    Growth (action M e c k) (fun u => u.val.length+1) (k+1+m*(l+1)) (m+1) := by
  classical
  exact WeightedBallGrowth.grow (action M e c k) _ (fun u => u.val.length≤l) (l+1) (k+1)
    (Nat.add_le_add_right lk 1) (fun _ h => Nat.add_le_add_right h 1)
    (fun u => Nat.add_le_add_right u.property 1)
    (full M reach e c k size (fun _ h => perm _ (h.trans kd)))
    (noChain M reach e c l k D lk kd money perm late) m

#print axioms full
#print axioms noChain
#print axioms growth
end LongReturns.OrbitWindow
