import FastHole

/-! Choose the switching radius after seeing a first move. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem trackFirst (M : DFA α Q) (e : I→Q) (c : Q→I) (v : List α)
    (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : I) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I)) :
    ret M e c u z∈({x,y} : Finset I) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

private theorem firstMove (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (hl : 2*k+1≤L)
    (money : Fintype.card Q+2<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fy : ∀ w : List α,w.length≤0 → ret M e c w y=y)
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    Invar M e c k {x,y} := by
  let B : Finset I:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackFirst M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackFirst M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  have second (u : List α) (ul : u.length≤k) : ret M e c u y∈B := by
    classical
    by_contra outside
    have stable (s : List α) (sl : s.length≤k) : ret M e c s x=x := by
      rcases mem_insert.mp (first s sl) with eq|eq
      · exact eq
      have hy : X.image (ret M e c s)=univ.erase y := by
        rw [hole,image_erase (perm s sl),
          image_univ_of_surjective (Finite.surjective_of_injective (perm s sl)),mem_singleton.mp eq]
      exact (outside (after s hy u ul (by omega))).elim
    have moves : ∃ j : ℕ,∃ s : List α,s.length=j ∧ ret M e c s y≠y :=
      ⟨_,u,rfl,fun eq => outside (by rw [eq];simp [B])⟩
    let j:=Nat.find moves
    have jk : j≤k := le_trans (Nat.find_min' moves (m:=u.length)
      ⟨u,rfl,fun eq => outside (by rw [eq];simp [B])⟩) ul
    obtain ⟨s,sj,move⟩:=Nat.find_spec moves
    change s.length=j at sj
    have pos : 0<j:=by
      by_contra! zero
      exact move (fy s (by omega))
    have fixed (t : List α) (tl : t.length≤j-1) : ret M e c t y=y := by
      by_contra ne
      have low : j≤t.length:=Nat.find_min' moves ⟨t,rfl,ne⟩
      omega
    obtain ⟨w,wl,wy⟩:=exposeFast M reach e c onto v x y xy hit k (j-1) (L-j-1)
      (by omega) (by omega) (by omega) lo fixed perm X xc hole (fun t tl => avoid t (by omega))
    rcases mem_insert.mp (after w wy s (by omega) (by omega)) with eq|eq
    · exact xy (perm s (by omega) ((stable s (by omega)).trans eq.symm))
    exact move (mem_singleton.mp eq)
  apply OrbitWindow.reflect M e c k k le_rfl perm B
  intro i hi u hu
  rcases mem_insert.mp hi with rfl|j
  · exact first u.val hu
  rw [mem_singleton.mp j]
  exact second u.val u.property

theorem dynamicPair (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (hl : 2*k+1≤L)
    (money : Fintype.card Q+2<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fixed : ∀ w : List α,w.length≤0 → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I) := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  rcases omits xy _ hit X xc inj with hole|hole
  · exact firstMove M reach a e c onto entry lo v x y xy hit k L hl money perm
      (fun w wl => (fixed w wl).2) X xc hole avoid
  rw [show ({x,y} : Finset I)={y,x} from pair_comm _ _]
  exact firstMove M reach a e c onto entry lo v y x xy.symm hit.symm k L hl money perm
    (fun w wl => (fixed w wl).1) X xc hole avoid

#print axioms dynamicPair
end LongReturns.Row56
