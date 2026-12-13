import ExitLayers

/-! Once both omitted labels have occurred, a short return starting
at either omission must end with an allowed omission. In particular,
the first exit from the pair sends both labels to the same image. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
theorem leaveTogether (f g : I→I) (x y : I) (ne : x≠y) (hit : g x=g y)
    (tests : ∀ z∈({x,y} : Finset I), Set.InjOn f ((univ.erase z : Finset I) : Set I) ∧
      Set.InjOn g (((univ.erase z).image f) : Set I))
    (out : f x∉({x,y} : Finset I)) : f x=f y := by
  let Y:=(univ.erase x).image f
  have xi:=tests x (mem_insert_self _ _)
  have yi:=tests y (by simp)
  have sz : Y.card+1=Fintype.card I:=by
    have p:=card_le_univ ({x} : Finset I)
    unfold Y
    rw [card_image_iff.mpr xi.1,card_erase_of_mem (mem_univ _),card_univ]
    rw [card_singleton] at p
    omega
  have mem : f x∈Y:=by
    rcases omits ne _ hit Y sz xi.2 with h|h
    · rw [h]
      exact mem_erase.mpr ⟨fun eq => out (mem_insert.mpr (.inl eq)),mem_univ _⟩
    rw [h]
    exact mem_erase.mpr ⟨fun eq => out (mem_insert.mpr (.inr (mem_singleton.mpr eq))),mem_univ _⟩
  obtain ⟨i,hi,eq⟩:=mem_image.mp mem
  by_cases eqy : i=y
  · exact (eqy ▸ eq : f y=f x).symm
  exact ((mem_erase.mp hi).1 (yi.1 (mem_erase.mpr ⟨eqy,mem_univ _⟩)
    (mem_erase.mpr ⟨ne,mem_univ _⟩) eq)).elim

theorem bothErase (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h L : ℕ) (lk : l≤k) (kh : k≤h) (hl : h+k+1≤L)
    (money : Fintype.card Q<h+k+l+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fixed : ∀ w : List α,w.length≤l → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ u : List α,u.length≤L-h-1 → ∀ z∈({x,y} : Finset I),
      Set.InjOn (ret M e c u) ((univ.erase z : Finset I) : Set I) ∧
      Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I) := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  intro u ul
  have lift (z : I) (w : List α) (wl : w.length≤h)
      (wz : X.image (ret M e c w)=univ.erase z) :
      Set.InjOn (ret M e c u) ((univ.erase z : Finset I) : Set I) ∧
      Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I) := by
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    have all:=avoid ((w++[a])++u) (by simp;omega)
    rw [fn] at all
    rw [←wz,image_image]
    refine ⟨?_,all.2⟩
    intro i hi j hj eq
    obtain ⟨s,hs,rfl⟩:=mem_image.mp hi
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hj
    exact congrArg (ret M e c w) (all.1 hs ht eq)
  intro z hz
  rcases omits xy _ hit X xc inj with hole|hole
  · obtain ⟨w,wl,wy⟩:=exposeFast M reach e c onto v x y xy hit k l h lk kh money lo
      (fun w wl => (fixed w wl).2) perm X xc hole (fun w wl => avoid w (by omega))
    rcases mem_insert.mp hz with rfl|eq
    · rw [←hole]
      exact avoid u (by omega)
    rw [mem_singleton.mp eq]
    exact lift y w wl wy
  obtain ⟨w,wl,wx⟩:=exposeFast M reach e c onto v y x xy.symm hit.symm k l h lk kh money lo
    (fun w wl => (fixed w wl).1) perm X xc hole (fun w wl => avoid w (by omega))
  rcases mem_insert.mp hz with rfl|eq
  · exact lift _ w wl wx
  rw [mem_singleton.mp eq,←hole]
  exact avoid u (by omega)

set_option maxHeartbeats 1800000 in
theorem doubleExit (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h L : ℕ) (lk : l≤k) (kh : k≤h) (hl : h+k+1≤L)
    (money : Fintype.card Q<h+k+l+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fixed : ∀ w : List α,w.length≤l → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    2+min (2*k) (L-h-1+l)≤(pool c {x,y}).card := by
  classical
  let B:Finset I:={x,y}
  have xc : x∈B:=mem_insert_self _ _
  have yc : y∈B:=by simp [B]
  have bc : B.card=2:=card_pair xy
  have bp : B≠univ:=by intro eq;rw [eq,card_univ] at bc;omega
  have ei : Function.Injective e:=fun _ _ p => perm [] (by simp) (congrArg c p)
  have st : Invar M e c k B :=
    keepPair M reach a e c onto entry lo v x y xy hit k l h L lk kh hl money perm fixed fail
  let E (u : List α):=∃ i∈B, ret M e c u i∉B
  change 2+min (2*k) (L-h-1+l)≤(pool c B).card
  by_cases found : ∃ u : List α,u.length≤L-h-1 ∧ E u
  swap
  · have ix : Invar M e c l {x}:=by
      intro w wl i
      simp only [mem_singleton]
      have f:=(fixed w wl).1
      exact ⟨fun eq => perm w (wl.trans lk) (eq.trans f.symm),fun eq => eq ▸ f⟩
    have inc : ({x} : Finset I)⊂B:=by
      refine ⟨singleton_subset_iff.mpr xc,?_⟩
      intro s
      have :=card_le_card s
      rw [bc,card_singleton] at this
      omega
    by_contra! small
    exact forwardSplit M reach e c ei onto l (L-h-1) (by omega) B {x} (singleton_nonempty _)
      inc bp (fun w wl => st w (wl.trans lk))
      (fun w wl i hi => Classical.byContradiction (fun bad => found ⟨w,wl,i,hi,bad⟩)) ix (by omega)
  have ex : ∃ n : ℕ,∃ u : List α,u.length=n ∧ E u:=by
    obtain ⟨u,_,exit⟩:=found
    exact ⟨_,u,rfl,exit⟩
  obtain ⟨u,eq,exit⟩:=Nat.find_spec ex
  have length : u.length≤L-h-1:=by
    obtain ⟨w,wl,away⟩:=found
    rw [eq]
    exact (Nat.find_min' ex ⟨w,rfl,away⟩).trans wl
  have stay (w : List α) (wl : w.length<u.length) (i : I) (hi : i∈B) :
      ret M e c w i∈B := by
    by_contra bad
    have := Nat.find_min' ex (show ∃ t : List α,t.length=w.length ∧ E t from ⟨w,rfl,i,hi,bad⟩)
    omega
  obtain ⟨i,hi,out⟩:=exit
  have long : k<u.length:=by
    by_contra! b
    exact out ((st u b i).mpr hi)
  have test:=bothErase M reach a e c onto entry lo v x y xy hit k l h L lk kh hl money perm fixed fail u length
  have equal : ret M e c u x=ret M e c u y:=by
    rcases mem_insert.mp hi with rfl|p
    · exact leaveTogether _ _ _ _ xy hit test out
    rw [mem_singleton.mp p] at out
    have tr : ({x,y} : Finset I)={y,x}:=pair_comm _ _
    rw [tr] at test
    exact (leaveTogether _ _ _ _ xy.symm hit.symm test (by rwa [←tr])).symm
  have common (z : I) (hz : z∈B) : ret M e c u z=ret M e c u x := by
    rcases mem_insert.mp hz with rfl|p
    · rfl
    rw [mem_singleton.mp p,equal]
  have all (j : I) (hj : j∈B) : ret M e c u j∉B := by rwa [common j hj,←common i hi]
  have b:=exitPool M reach e c onto B ⟨x,xc⟩ bp k perm u long stay all
  rw [bc] at b
  omega

#print axioms leaveTogether
#print axioms bothErase
#print axioms doubleExit
end LongReturns.Row56
