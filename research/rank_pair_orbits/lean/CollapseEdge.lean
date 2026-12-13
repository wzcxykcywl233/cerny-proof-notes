import ThreePair

/-! If short returns preserve a pair, a blocked edge into that pair
can be sent to a single common endpoint by the singular return. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem pushReturn {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) (v : List α)
    {P T : ℕ} (cost : P+v.length+1≤T) {i j : I}
    (h : Cheap M P (e (ret M e c v i)) (e (ret M e c v j))) :
    Cheap M T (e i) (e j) := by
  have gate (t : I) : M.evalFrom (e t) (v++[a])=e (ret M e c v t) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  obtain ⟨w,wl,eq⟩:=h
  exact ⟨(v++[a])++w,by simp;omega,by rw [DFA.evalFrom_of_append _ _ (v++[a]) w,DFA.evalFrom_of_append _ _ (v++[a]) w,gate,gate];exact eq⟩

omit [Fintype Q] in
theorem common {M : DFA α Q} {e : I→Q} {P : ℕ} (p3 : PairIn M 3 P)
    {i j z : I} (u : Blocked M e P i z) (t : Blocked M e P j z) :
    Cheap M P (e i) (e j) := by
  have paint:=OddCycle.pull M e _ _ (OddCycle.fourPaint M P p3)
  have small : ({z,i,j} : Finset I).card≤4 := by
    have h:=card_insert_le z ({i,j} : Finset I)
    have g:=card_insert_le i ({j} : Finset I)
    rw [card_singleton] at g
    omega
  obtain ⟨col,ok⟩:=paint _ small
  have zi : col i≠col z:=fun eq => u (ok i (by simp) z (by simp) eq)
  have zj : col j≠col z:=fun eq => t (ok j (by simp) z (by simp) eq)
  exact ok i (by simp) j (by simp) (by omega)

omit [Fintype Q] [DecidableEq Q] in
theorem collapseEdge {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    {v : List α} {x y : I} (hit : ret M e c v x=ret M e c v y)
    (st : Invar M e c k ({x,y}:Finset I))
    {U : Finset I} (cu : Cell M e c k U)
    {P T : ℕ} (cost : P+v.length+1+(U.card-1)*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈({x,y}:Finset I),Blocked M e T i j) :
    ∀ i∈U,Blocked M e P (ret M e c v i) (ret M e c v x) := by
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro t ht
  let D:=action M e c k
  obtain ⟨v',vh⟩:=cu.2.2.2 i hi t ht
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D i (U.erase t)
    ⟨v',by change (action M e c k).evalFrom i v'∉U.erase t;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem ht] at wl
  have atT : D.evalFrom i w=t := by
    by_contra no
    exact out (mem_erase.mpr ⟨no,cellWord cu i hi w⟩)
  have stay (l : List (Letter α k)) : D.evalFrom j l∈({x,y}:Finset I) := by
    induction l using List.reverseRecOn with
    | nil => exact hj
    | append_singleton l g ih =>
      rw [DFA.evalFrom_of_append]
      exact (st g.val g.property _).mpr ih
  have atX : ret M e c v (D.evalFrom j w)=ret M e c v x := by
    rcases mem_insert.mp (stay w) with h|h
    · rw [h]
    rw [mem_singleton.mp h,hit]
  have h:=pushHard entry cost wl ed
  intro cheap
  apply h
  apply pushReturn entry v (P:=P) le_rfl
  change Cheap M P (e (ret M e c v (D.evalFrom i w))) (e (ret M e c v (D.evalFrom j w)))
  rw [atT,atX]
  exact cheap

theorem amounts (p q : ℕ) (pos : 0<p) (other : 0<q) (total : p+q=9) :
    p*q-1≤19 ∧ (Nat.Coprime p q ∨ (p=3 ∧ q=6 ∨ p=6 ∧ q=3)) := by
  have up : p≤8:=by omega
  have eq : q=9-p:=by omega
  rw [eq]
  interval_cases p <;> decide

omit [Fintype Q] [DecidableEq Q] in
theorem allAcross {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {k : ℕ}
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    {U V : Finset I} (cu : Cell M e c k U) (cv : Cell M e c k V)
    (cop : Nat.Coprime U.card V.card)
    {P T : ℕ} (cost : P+(U.card*V.card-1)*(k+1)≤T)
    (hard : ∃ i∈U,∃ j∈V,Blocked M e T i j) :
    ∀ i∈U,∀ j∈V,Blocked M e P i j := by
  obtain ⟨i,hi,j,hj,ed⟩:=hard
  intro b hb r hr
  obtain ⟨w,wl,wi,wj⟩:=productOrbit (action M e c k) U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 i hi j hj b hb r hr
  have p:=pushHard entry cost wl ed
  rw [wi,wj] at p
  exact p

#print axioms pushReturn
#print axioms common
#print axioms collapseEdge
#print axioms allAcross
end LongReturns.Window57
