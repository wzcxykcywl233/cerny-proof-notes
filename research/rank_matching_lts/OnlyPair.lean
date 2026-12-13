import OneHole

/-! Extend the one-hole argument to all return words in a longer
window. Both of the complementary ten-sets have to survive. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem allTests (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α) (L : ℕ)
    (lo : 3 ≤ Fintype.card I)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∃ X : Finset I, X.card+1=Fintype.card I ∧ (∀ u : List α,u.length≤L+v.length+1 → Set.InjOn (ret M e c u) (X : Set I)) ∧
      ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I) := by
  unfold PairIn at fail
  push Not at fail
  obtain ⟨p,_,bad⟩:=fail
  have inj (u : List α) (ul : u.length≤L+v.length+3) :
      Function.Injective (fun i => M.evalFrom (p i) u) := by
    intro i j eq
    by_contra ne
    exact bad i j ne ⟨u,ul,eq⟩
  let g (i) := c (p i)
  let X := univ.image g
  have gi : Function.Injective g := by
    intro i j h
    apply inj [a] (by simp)
    change M.step (p i) a=M.step (p j) a
    rw [entry,entry];exact congrArg e h
  have card : X.card+1=Fintype.card I:=by
    rw [show X=univ.image g from rfl,card_image_of_injective _ gi,card_univ,Fintype.card_fin]
    omega
  have injX (u : List α) (ul : u.length≤L+v.length+2) :
      Set.InjOn (fun i => M.evalFrom (e i) u) (X : Set I) := by
    intro i hi j hj h
    obtain ⟨s,_,rfl⟩:=mem_image.mp hi
    obtain ⟨t,_,rfl⟩:=mem_image.mp hj
    refine congrArg g (inj (a::u) (by simp;omega) ?_)
    simp only [DFA.evalFrom_cons,entry]
    exact h
  have act (w : List α) (i : I) : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have ri (w : List α) (wl : w.length≤L+v.length+1) :
      Set.InjOn (ret M e c w) (X : Set I) := by
    intro i hi j hj h
    apply injX (w++[a]) (by simp;omega) hi hj
    simp only [act,h]
  refine ⟨X,card,ri,?_⟩
  intro w wl
  refine ⟨ri w (by omega),?_⟩
  intro i hi j hj h
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hi
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hj
  refine congrArg (ret M e c w) (injX ((w++[a])++(v++[a])) (by simp;omega) hs ht ?_)
  simp only [DFA.evalFrom_of_append _ _ (w++[a]) (v++[a]),act,h]

private theorem otherHole (M : DFA α Q)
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

set_option maxHeartbeats 1600000 in
theorem onlyPair (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k h L : ℕ) (kh : k≤h) (hl : h≤L) (money : Fintype.card Q<h+k+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ t : List α,t.length+h≤L+v.length →
      Set.InjOn (ret M e c t) ((univ.erase x : Finset I) : Set I) ∧
      Set.InjOn (ret M e c t) ((univ.erase y : Finset I) : Set I) := by
  obtain ⟨X,xc,inj,avoid⟩:=allTests M a e c entry v L lo fail
  intro t tl
  have after (z : I) (w : List α) (wl : w.length≤h)
      (missing : X.image (ret M e c w)=univ.erase z) :
      Set.InjOn (ret M e c t) ((univ.erase z : Finset I) : Set I) := by
    have fn : ret M e c ((w++[a])++t)=(ret M e c t) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++t))=c (M.evalFrom (e (ret M e c w i)) t)
      rw [DFA.evalFrom_of_append,step]
    have keep:=inj ((w++[a])++t) (by simp;omega)
    rw [fn] at keep
    rw [←missing]
    intro i hi j hj eq
    obtain ⟨s,hs,rfl⟩:=mem_image.mp hi
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hj
    exact congrArg (ret M e c w) (keep hs hu eq)
  rcases omits xy _ hit X xc (inj v (by omega)) with left|right
  · obtain ⟨w,wl,wy⟩:=otherHole M reach e c onto v x y xy hit k h kh money perm
      X xc left (fun w wl => avoid w (by omega))
    exact ⟨left ▸ inj t (by omega),after y w wl wy⟩
  obtain ⟨w,wl,wx⟩:=otherHole M reach e c onto v y x xy.symm hit.symm k h kh money perm
    X xc right (fun w wl => avoid w (by omega))
  exact ⟨after x w wl wx,right ▸ inj t (by omega)⟩

#print axioms onlyPair
end LongReturns.Row56
