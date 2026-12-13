import SwitchPair

/-! A defect-one hard set must expose both missing labels soon enough.
Otherwise both complementary physical pools would have to grow too long. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem trackHole (M : DFA α Q) (e : I→Q) (c : Q→I) (v : List α)
    (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : I) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I)) :
    ret M e c u z∈({x,y} : Finset I) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

private theorem exposeHole (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k h : ℕ) (kh : k≤h) (money : Fintype.card Q<h+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤h →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    ∃ w : List α,w.length≤h ∧ X.image (ret M e c w)=univ.erase y := by
  by_contra! no
  have same (w : List α) (wl : w.length≤h) : X.image (ret M e c w)=univ.erase x := by
    obtain ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I := by rwa [card_image_iff.mpr wi]
    exact (omits xy _ hit _ sz ok).resolve_right (no w wl)
  have fixed (w : List α) (wl : w.length≤k) : ret M e c w x=x := by
    have t:=same w (wl.trans kh)
    have inj:=perm w wl
    rw [hole,image_erase inj,image_univ_of_surjective (Finite.surjective_of_injective inj)] at t
    by_contra ne
    have bad : ret M e c w x∈univ.erase x:=mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [←t] at bad
    exact notMem_erase _ _ bad
  let D:=univ.filter (fun q => c q=x)
  have dm (q : Q) : q∈D ↔ c q=x := by simp [D]
  have prop : D≠univ := by
    obtain ⟨q,eq⟩:=onto y
    intro all
    exact xy (((dm q).mp (all ▸ mem_univ _)).symm.trans eq)
  have co : Dᶜ≠univ := by
    obtain ⟨q,eq⟩:=onto x
    intro all
    exact mem_compl.mp (show q∈Dᶜ from all ▸ mem_univ _) ((dm q).mpr eq)
  have one:=short_ball M reach {e x} D (singleton_nonempty _) prop k (by
    intro q hq w wl
    rw [mem_singleton.mp hq]
    exact (dm _).mpr (fixed w wl))
  have ei : Function.Injective e := fun _ _ h' => perm [] (by simp) (congrArg c h')
  have pos : X.Nonempty := ⟨y,by rw [hole];exact mem_erase.mpr ⟨xy.symm,mem_univ _⟩⟩
  have many:=short_ball M reach (X.image e) Dᶜ (pos.image _) co h (by
    intro q hq w wl
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    have mem:=mem_image_of_mem (ret M e c w) hi
    rw [same w wl] at mem
    exact mem_compl.mpr (fun a => (mem_erase.mp mem).1 ((dm _).mp a)))
  rw [card_singleton] at one
  rw [card_image_of_injective _ ei,card_compl] at many
  have := D.card_le_univ
  omega

set_option maxHeartbeats 1000000 in
private theorem orientedHole (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l L : ℕ) (lk : l<k) (budget : k+l+1≤L)
    (money : Fintype.card Q+l+1<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3))
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    ∀ t : List α,t.length≤l → ret M e c t x=x ∧ ret M e c t y=y := by
  let B : Finset I:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackHole M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackHole M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  intro t tl
  have tk : t.length<k := by omega
  have ti:=perm t tk.le
  have fx : ret M e c t x=x := by
    by_contra ne
    have swap : ret M e c t x=y:=mem_singleton.mp ((mem_insert.mp (first t tk.le)).resolve_left ne)
    have ty : X.image (ret M e c t)=univ.erase y := by
      rw [hole,image_erase ti,image_univ_of_surjective (Finite.surjective_of_injective ti),swap]
    have st : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈B ↔ i∈B := by
      apply OrbitWindow.reflect M e c k k le_rfl perm B
      intro i hi u hu
      change ret M e c u.val i∈B
      rcases mem_insert.mp hi with rfl|h
      · exact first u.val hu
      rw [mem_singleton.mp h]
      exact after t ty u.val u.property (by have := u.property;omega)
    exact fail (switchPair M hs reach a e c onto entry lo v x y xy hit k perm st t tk swap L
      (by omega) (by omega))
  refine ⟨fx,?_⟩
  obtain ⟨w,wl,wy⟩:=exposeHole M reach e c onto v x y xy hit k (L-l-1) (by omega)
    (by omega) perm X xc hole (fun w wl => avoid w (by omega))
  exact mem_singleton.mp ((mem_insert.mp (after w wy t tk.le (by omega))).resolve_left
    (fun eq => xy (ti (fx.trans eq.symm))))

theorem oneHole (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l L : ℕ) (lk : l<k) (budget : k+l+1≤L)
    (money : Fintype.card Q+l+1<L+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ t : List α,t.length≤l → ret M e c t x=x ∧ ret M e c t y=y := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  rcases omits xy _ hit X xc inj with hole|hole
  · exact orientedHole M hs reach a e c onto entry lo v x y xy hit k l L lk budget money perm fail
      X xc hole avoid
  intro t tl
  exact (orientedHole M hs reach a e c onto entry lo v y x xy.symm hit.symm k l L lk budget money
    perm fail X xc hole avoid t tl).symm

#print axioms oneHole
end LongReturns.Row56
