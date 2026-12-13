import PaintFive

/-! Move the missing point of a five-set outside a fixed independent
triple. Each actual movement uses a forward word. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive
open SplitWindow (Closed expand inc)
variable {α Q I : Type} [DecidableEq I] [Fintype I] [DecidableEq Q]

theorem orbitSix (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U : Finset I) (uc : U.card=6) (st : Closed (action M e c k) U)
    (whole : ∀ S : Finset I,S.Nonempty → S⊂U → ¬Closed (action M e c k) S)
    (B : ℕ) (p3 : PairIn M 3 B) :
    ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,col i=col j → Cheap M (B+3*(k+1)) (e i) (e j) := by
  classical
  let R (i j : I) := ¬Cheap M B (e i) (e j)
  have sym (i j : I) (h : R i j) : R j i := fun e' => h e'.symm
  have four:=OddCycle.pull M e _ _ (OddCycle.fourPaint M B p3)
  have free (i j h : I) (p : R i j) (q : R i h) (r : R j h) : False := by
    have sz : ({i,j,h}:Finset I).card≤4 := by
      have g:=card_insert_le i ({j,h}:Finset I)
      have g':=card_insert_le j ({h}:Finset I)
      rw [card_singleton] at g'
      omega
    obtain ⟨f,good⟩ := four _ sz
    have ij : f i≠f j := fun eq => p (good _ (by simp) _ (by simp) eq)
    have ih : f i≠f h := fun eq => q (good _ (by simp) _ (by simp) eq)
    have jh : f j≠f h := fun eq => r (good _ (by simp) _ (by simp) eq)
    omega
  obtain ⟨S,sub,sc,ind⟩:=independentTriple R sym free U uc
  let D:=action M e c k
  let T (i j : I) := ¬Cheap M (B+3*(k+1)) (e i) (e j)
  suffices ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,T i j → col i≠col j by
    obtain ⟨col,ok⟩:=this
    exact ⟨col,fun i hi j hj eq => by by_contra fail;exact ok i hi j hj fail eq⟩
  apply OddCycle.extend T (fun _ _ h h' => h h'.symm) U 4 (by decide) (by omega)
  intro Y small yc
  by_cases tiny : Y.card≤4
  · obtain ⟨f,ok⟩:=four _ tiny
    exact ⟨f,fun i hi j hj h eq => h (inc (ok i hi j hj eq) (by omega))⟩
  have one : (U\Y).card=1:=by rw [card_sdiff_of_subset small];omega
  obtain ⟨x,eq⟩:=card_eq_one.mp one
  have xu : x∈U:=(mem_sdiff.mp (show x∈U\Y from eq ▸ mem_singleton_self _)).1
  have fresh : ∃ w : List (Letter α k),w.length≤3 ∧ D.evalFrom x w∉S := by
    by_contra! bad
    have strict : S⊂U := ssubset_of_subset_of_ne sub (fun h => by rw [h] at sc;omega)
    have b:=expand D U whole {x} S (by simp) strict 3 (by
      intro w wl j hj
      obtain rfl:=mem_singleton.mp hj
      exact bad w wl)
    rw [card_singleton] at b
    omega
  obtain ⟨w,wl,avoid⟩:=fresh
  let f (i : I):=D.evalFrom i w
  obtain ⟨g,ge⟩:=GenericHoles.eval_perm D (fun b => perm b.val b.property) w
  have inj : Function.Injective f:=fun i j h => g.injective ((ge _).symm.trans (h.trans (ge _)))
  have closed : U.image f=U := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ inj])
    apply image_subset_iff.mpr
    intro i hi
    have stay (v : List (Letter α k)) (j : I) (hj : j∈U) : D.evalFrom j v∈U := by
      induction v generalizing j with
      | nil => exact hj
      | cons b v ih => exact ih _ (st _ hj b)
    exact stay w _ hi
  have cover : S⊆Y.image f := by
    intro i hi
    obtain ⟨j,ju,h⟩:=mem_image.mp (show i∈U.image f by rw [closed];exact sub hi)
    refine mem_image.mpr ⟨j,?_,h⟩
    by_contra no
    have jx := mem_singleton.mp (show j∈({x}:Finset I) by rw [←eq];exact mem_sdiff.mpr ⟨ju,no⟩)
    apply avoid
    rw [jx] at h
    change f x∈S
    rw [h]
    exact hi
  obtain ⟨col,ok⟩:=paintFive R sym free _ S (by rw [card_image_of_injective _ inj];omega) cover sc ind
  refine ⟨col ∘ f,?_⟩
  intro i hi j hj h eq'
  apply ok (f i) (mem_image_of_mem _ hi) (f j) (mem_image_of_mem _ hj) _ eq'
  intro cheap
  exact h (inc (pullEdge M a e c entry k w B i j cheap)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _))
#print axioms orbitSix
end LongReturns.Window55
