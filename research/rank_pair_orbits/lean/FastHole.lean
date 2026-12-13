import OneHole
import SplitLabels

/-! The fixed second label provides an extra disjoint ball in the
complement of the first label, shortening the wait to switch the hole. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] in
private theorem trackFast (M : DFA α Q) (e : I→Q) (c : Q→I) (v : List α)
    (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : I) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set I)) :
    ret M e c u z∈({x,y} : Finset I) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)

theorem forwardSplit (M : DFA α Q)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) (e : I → Q) (c : Q → I)
    (einj : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (O Z : Finset I) (znon : Z.Nonempty) (inc : Z⊂O) (proper : O≠univ)
    (big : Invar M e c l O)
    (forward : ∀ w : List α,w.length≤k → ∀ x∈O,ret M e c w x∈O) (small : Invar M e c l Z)
    (cap : (pool c O).card<O.card+k+l) : False := by
  classical
  let V := O\Z
  have vn : V.Nonempty := sdiff_nonempty.mpr (not_subset.mpr ((ssubset_iff_of_subset inc.le).mp inc))
  have subV : V⊆O := sdiff_subset
  have subZ : Z⊆O := inc.le
  have vi : Invar M e c l V := by
    intro s sl i
    simp only [V,mem_sdiff,big s (by omega) i,small s sl i]
  have bp : pool c O≠univ := by
    obtain ⟨i,hi⟩ : ∃ i,i∉O := by by_contra! h; exact proper (eq_univ_of_forall h)
    obtain ⟨q,eq⟩ := onto i
    intro hp
    have mem : q∈pool c O := hp ▸ mem_univ _
    exact hi (eq ▸ (mem_filter.mp mem).2)
  let B := ball M e O l
  have subsetBall (X : Finset I) (sub : X⊆O) (Xinv : Invar M e c l X)
      (q : Q) (hq : q∈ball M e X l) : q∈B ∧ c q∈X := by
    obtain ⟨i,hi,w,wl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    exact ⟨(ball_mem _ _ _ _ _).mpr ⟨i,sub hi,w,wl,rfl⟩,(Xinv w wl i).mpr hi⟩
  have eg (X : Finset I) (xn : X.Nonempty) (sub : X⊆O) (Xinv : Invar M e c l X) :
      X.card+l≤(ball M e X l).card := by
    have notAll : ball M e X l≠univ := by
      intro eq
      apply bp
      apply eq_univ_of_forall;intro q
      exact mem_filter.mpr ⟨mem_univ _,sub (subsetBall X sub Xinv q (eq ▸ mem_univ _)).2⟩
    have h := short_ball M reach (X.image e) (ball M e X l) (xn.image _) notAll l (by
      rintro q hq w wl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (ball_mem _ _ _ _ _).mpr ⟨i,hi,w,wl,rfl⟩)
    rwa [card_image_of_injective _ einj] at h
  have zball := eg Z znon subZ small
  have vball := eg V vn subV vi
  have dis : Disjoint (ball M e Z l) (ball M e V l) := by
    apply disjoint_left.mpr;intro q hz hv
    exact (mem_sdiff.mp (subsetBall V subV vi q hv).2).2 (subsetBall Z subZ small q hz).2
  have union : ball M e Z l ∪ ball M e V l ⊆ B :=
    union_subset (fun q h => (subsetBall Z subZ small q h).1) (fun q h => (subsetBall V subV vi q h).1)
  have all := card_le_card union
  rw [card_union_of_disjoint dis] at all
  have bn : B.Nonempty := by
    obtain ⟨i,hi⟩ := znon
    exact ⟨e i,(ball_mem _ _ _ _ _).mpr ⟨i,subZ hi,[],by simp,rfl⟩⟩
  have ext := short_ball M reach B (pool c O) bn bp (k-l) (by
    intro q hq w wl
    obtain ⟨i,hi,v,vl,rfl⟩ := (ball_mem _ _ _ _ _).mp hq
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have h := forward (v++w) (by simp;omega) i hi
    simpa [ret,SaturatedRows.row,DFA.evalFrom_of_append] using h)
  have cv : V.card=O.card-Z.card := card_sdiff_of_subset subZ
  have le := card_le_card subZ
  omega


theorem exposeFast (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h : ℕ) (lk : l≤k) (kh : k≤h) (money : Fintype.card Q<h+k+l+Fintype.card I)
    (lo : 3≤Fintype.card I)
    (fy : ∀ w : List α,w.length≤l → ret M e c w y=y)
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
  have ei : Function.Injective e := fun _ _ h' => perm [] (by simp) (congrArg c h')
  have singleton (i : I) (f : ∀ w : List α,w.length≤l → ret M e c w i=i) :
      Invar M e c l {i} := by
    intro w wl j
    simp only [mem_singleton]
    exact ⟨fun eq => perm _ (wl.trans lk) (eq.trans (f _ wl).symm),fun eq => eq ▸ f w wl⟩
  have big : Invar M e c l X := by
    intro w wl i
    rw [hole]
    simp only [mem_erase,mem_univ,and_true]
    exact not_congr (by simpa only [mem_singleton] using singleton x (fun s sl => fixed _ (sl.trans lk)) w wl i)
  have forward (w : List α) (wl : w.length≤h) (i : I) (hi : i∈X) : ret M e c w i∈X := by
    have p:=mem_image_of_mem (ret M e c w) hi
    rw [same _ wl,←hole] at p
    exact p
  have sub : ({y} : Finset I) ⊂ X := by
    refine ⟨singleton_subset_iff.mpr ?_,?_⟩
    · rw [hole]
      exact mem_erase.mpr ⟨xy.symm,mem_univ _⟩
    · intro s
      have := card_le_card s
      rw [card_singleton] at this
      omega
  have np : X≠univ:=by intro eq; rw [eq,card_univ] at xc;omega
  have prop : (pool c X)ᶜ≠univ:=by
    obtain ⟨q,cq⟩:=onto y
    intro eq
    apply mem_compl.mp (show q∈(pool c X)ᶜ from eq ▸ mem_univ _)
    exact mem_filter.mpr ⟨mem_univ _,by rw [cq];exact sub.1 (mem_singleton_self y)⟩
  have one:=short_ball M reach {e x} (pool c X)ᶜ (singleton_nonempty _) prop k (by
    intro q hq w wl
    rw [mem_singleton.mp hq]
    apply mem_compl.mpr
    intro bad
    have h' : ret M e c w x∈X:=(mem_filter.mp bad).2
    rw [fixed w wl,hole] at h'
    exact notMem_erase _ _ h')
  rw [card_singleton,card_compl] at one
  exact forwardSplit M reach e c ei onto l h (lk.trans kh) X {y}
    (singleton_nonempty _) sub np big forward (singleton y fy) (by omega)

private theorem orientedFast (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h L : ℕ) (lk : l≤k) (kh : k≤h) (hl : h+k+1≤L)
    (money : Fintype.card Q<h+k+l+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fy : ∀ w : List α,w.length≤l → ret M e c w y=y)
    (X : Finset I) (xc : X.card+1=Fintype.card I) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set I) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set I)) :
    Invar M e c k {x,y} := by
  let B : Finset I:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackFast M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackFast M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2
  obtain ⟨w,wl,wy⟩:=exposeFast M reach e c onto v x y xy hit k l h lk kh money lo fy perm
      X xc hole (fun u ul => avoid u (by omega))
  apply OrbitWindow.reflect M e c k k le_rfl perm B
  intro i hi u hu
  change ret M e c u.val i∈B
  rcases mem_insert.mp hi with rfl|j
  · exact first u.val hu
  rw [mem_singleton.mp j]
  exact after w wy u.val u.property (by have := u.property;omega)

theorem keepPair (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k l h L : ℕ) (lk : l≤k) (kh : k≤h) (hl : h+k+1≤L)
    (money : Fintype.card Q<h+k+l+Fintype.card I)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fixed : ∀ w : List α,w.length≤l → ret M e c w x=x ∧ ret M e c w y=y)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I) := by
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  rcases omits xy _ hit X xc inj with hole|hole
  · exact orientedFast M reach a e c onto entry lo v x y xy hit k l h L lk kh hl money perm
      (fun w wl => (fixed w wl).2) X xc hole avoid
  rw [show ({x,y} : Finset I)={y,x} from pair_comm _ _]
  exact orientedFast M reach a e c onto entry lo v y x xy.symm hit.symm k l h L lk kh hl money perm
    (fun w wl => (fixed w wl).1) X xc hole avoid

#print axioms forwardSplit
#print axioms exposeFast
#print axioms keepPair
end LongReturns.Row56
