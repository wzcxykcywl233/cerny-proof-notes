import TwoTurns
import SplitLabels

/-! A six-point word from the first turn pays for the last triple.
The actual prefix continues through the second turn. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem eightCost (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 8≤Fintype.card Q)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤15*v.length+4*((k+1)+(l+1))+7*toll (k+1) (l+1)+11*Fintype.card Q+6 := by
  obtain ⟨⟨z,zl,z5⟩,p5⟩ := bounds M hs a 8 (by decide) e c entry onto l k lk perm all chain v bad
  have low : (univ.image (ret M e c v)).card≤7 := by
    have up := (univ.image (ret M e c v)).card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 8)).card := by
      simp only [card_univ,Fintype.card_fin] at up ⊢
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  obtain ⟨one,_⟩ := turns M a e c entry (by decide) l k lk perm all chain v bad
  obtain ⟨u,X,ul,xc,lands⟩ := continueAt M e 7 _ (by decide) one (a::(v++[a])) _ low
    (fun q => ⟨_,mem_image_of_mem _ (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  have six : (univ.image (fun q => M.evalFrom q u)).card≤6 := by
    have sub : univ.image (fun q => M.evalFrom q u) ⊆ X.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := lands q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans xc)
  have eight : (univ.image (fun q => M.evalFrom q [a])).card≤8 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p4 := LowWord.Reuse.reuse M hs [a] 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) eight _ p5
  have p3 := LowWord.Reuse.reuse M hs u 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) six _ p4
  obtain ⟨y,yl,yr⟩ := drop M 5 _ p5 _ z5
  have z4 : (univ.image (fun q => M.evalFrom q (z++y))).card≤4 := by
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using yr
  obtain ⟨w,hw,wl⟩ := SixPrice.finish M hs (by omega) _ z4 _ _ p4 p3
  simp only [List.length_cons,List.length_append,List.length_nil] at ul wl
  exact ⟨w,hw,by omega⟩

#print axioms eightCost
end LongReturns.OrbitWindow

/-! Select the first transitive menu. Combine the preceding invariant
cut with the initial permutation window to control the cheaper menu. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows WeightedBallGrowth
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem jointMenu {I : Type} [Fintype I] [DecidableEq I] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-Fintype.card I+1)
    (late : (Fintype.card Q-Fintype.card I)/2+1<v.length) :
    ∃ l k : ℕ,l≤k ∧ k<v.length ∧ Trans M e c k ∧ Two M e c l k ∧
      2*k+l≤Fintype.card Q-Fintype.card I+3 ∧
      v.length+l≤Fintype.card Q-Fintype.card I+2 := by
  classical
  let N := Fintype.card Q-Fintype.card I
  have ei : Function.Injective e := fun _ _ h => perm [] (by simp;omega) (congrArg c h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have start : Trans M e c (N/2+1) :=
    full M reach e c _ (by omega) (fun _ h => perm _ (by omega))
  have ex : ∃ k,Trans M e c k := ⟨_,start⟩
  let k := Nat.find ex
  have tr : Trans M e c k := Nat.find_spec ex
  have bound : k≤N/2+1 := Nat.find_min' ex start
  let l := min k (min (N+2-v.length) (N+3-2*k))
  have lk : l≤k := min_le_left _ _
  refine ⟨l,k,lk,by omega,tr,?_,by omega,by omega⟩
  by_cases eq : l=k
  · intro X Y xn xy yp sx _
    have xp : X≠univ := by
      intro all
      exact yp (eq_univ_of_forall (fun i => xy.1 (all ▸ mem_univ i)))
    obtain ⟨x,hx,a,out⟩ := full_can_leave _ tr X xn xp
    exact out (sx x hx a (a.property.trans eq.ge))
  by_cases strong : N<v.length-1+l
  · exact noChain M reach e c l k (v.length-1) lk (by omega) strong
      (fun _ h => perm _ (by omega)) ⟨v,bad⟩
  have prev : ¬ Trans M e c (k-1) := Nat.find_min ex (by omega)
  have inheritCut := SplitWindow.inherit M reach e c ei onto l (k-1) (by omega)
    (by omega) (fun _ h => perm _ (by omega)) prev
  intro X Y xn xy yp sx sy
  have closed (T : Finset I) (st : Stable (action M e c k) (fun u => u.val.length≤l) T) :
      SplitWindow.Closed (action M e c l) T := by
    intro i hi a
    exact st i hi ⟨a.val,a.property.trans lk⟩ a.property
  obtain ⟨x,hx⟩ := xn
  have hy := xy.1 hx
  rcases (inheritCut Y ⟨x,hy⟩ yp (closed _ sy)).2.2 X ⟨x,hx⟩
      (fun all => yp (eq_univ_of_forall (fun i => xy.1 (all ▸ mem_univ i)))) (closed _ sx) with same|other
  · exact xy.2 (by rw [same])
  · exact mem_compl.mp (show x∈Yᶜ from other ▸ hx) hy

/-- The linear price is also useful on a smaller terminal component. -/
theorem eightLinear (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-7) (late : (Fintype.card Q-8)/2+1<v.length)
    (lower : 8≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 5*w.length+437≤176*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  obtain ⟨w,hw,wl⟩ := eightCost M hs a e c entry onto lower l k lk
    (fun _ h => perm _ (h.trans_lt small)) tr two v bad
  simp only [Fintype.card_fin] at phys window
  unfold toll at wl
  exact ⟨w,hw,by omega⟩

theorem eightLate (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 8 → Q) (c : Q → Fin 8) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-7) (late : (Fintype.card Q-8)/2+1<v.length)
    (lower : 35≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩ := eightLinear M hs reach a e c entry v bad perm hi late (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lower
  rw [hj] at wl ⊢
  rw [show 35+j-1=j+34 by omega,show (j+34)^2=j*j+68*j+1156 by ring]
  exact ⟨w,hw,by omega⟩

#print axioms jointMenu
#print axioms eightLinear
#print axioms eightLate
end LongReturns.OrbitWindow
