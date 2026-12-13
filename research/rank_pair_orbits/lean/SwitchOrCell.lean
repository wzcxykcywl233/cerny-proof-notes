import FirstMove
import ThreeCells

/-! If the second possible hole cannot be exposed in time, its
complement expands for longer and must already be a single orbit. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows SplitWindow Window55
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private abbrev J := Fin 11

omit [Fintype Q] [DecidableEq Q] in
private theorem trackCell (M : DFA α Q) (e : J→Q) (c : Q→J) (v : List α)
    (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (z : J) (u : List α) (ui : Function.Injective (ret M e c u))
    (ok : Set.InjOn (ret M e c v) (((univ.erase z).image (ret M e c u)) : Set J)) :
    ret M e c u z∈({x,y} : Finset J) := by
  rw [image_erase ui,image_univ_of_surjective (Finite.surjective_of_injective ui)] at ok
  by_contra no
  have ax : x≠ret M e c u z := fun h => no (h ▸ mem_insert_self _ _)
  have ay : y≠ret M e c u z := fun h => no (h ▸ (by simp))
  exact xy (ok (mem_erase.mpr ⟨ax,mem_univ _⟩) (mem_erase.mpr ⟨ay,mem_univ _⟩) hit)


private theorem fixedOrbit (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (x : J) (k h : ℕ) (kh : k≤h) (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset J) (xc : X.card+1=Fintype.card J) (hole : X=univ.erase x)
    (forward : ∀ w : List α,w.length≤h → ∀ i∈X,ret M e c w i∈X) :
    (∀ u : List α,u.length≤k → ret M e c u x=x) ∧ Cell M e c k X := by
  classical
  have ei : Function.Injective e := fun _ _ eq => perm [] (by simp) (congrArg c eq)
  have xi : Invar M e c k X := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    exact fun i hi u ul => forward u.val (ul.trans kh) i hi
  have single : Invar M e c k {x} := by
    have eq : ({x}:Finset J)=Xᶜ:=by ext i;simp [hole]
    rw [eq]
    intro u ul i
    simp only [mem_compl,xi u ul i]
  have fixed (w : List α) (wl : w.length≤k) : ret M e c w x=x :=
    mem_singleton.mp ((single w wl x).mpr (mem_singleton_self _))
  have qi : Fintype.card J=11:=Fintype.card_fin _
  have xn : X.Nonempty:=card_pos.mp (by omega)
  have xp : X≠univ:=by intro eq;rw [eq,card_univ] at xc;omega
  have sp : ({x}:Finset J)≠univ := by
    intro eq
    have ecard:=congrArg Finset.card eq
    rw [card_singleton,card_univ] at ecard
    omega
  have sg:=grow M reach e c ei onto {x} (singleton_nonempty _) sp k single
  have pc : pool c X=(pool c {x})ᶜ:=by ext q;simp [pool,hole]
  rw [card_singleton] at sg
  have cap : (pool c X).card<X.card+h+k:=by rw [pc,card_compl];omega
  refine ⟨fixed,xn,xp,xi,?_⟩
  intro i hi j hj
  let D:=action M e c k
  let Z:=univ.filter (fun t => ∃ w : List (Letter α k),D.evalFrom i w=t)
  have zi : i∈Z:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : Z⊆X := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (xi g.val g.property _).mpr ih
  have small : Invar M e c k Z := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have eq : Z=X := by
    by_contra ne
    exact forwardSplit M reach e c ei onto k h kh X Z ⟨i,zi⟩
      (ssubset_of_subset_of_ne sub ne) xp xi forward small cap
  exact (mem_filter.mp (show j∈Z by rw [eq];exact hj)).2

theorem orientedCell (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (m k h L : ℕ) (mk : m≤k) (kh : k≤h) (hl : h+m+1≤L)
    (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (X : Finset J) (xc : X.card+1=Fintype.card J) (hole : X=univ.erase x)
    (avoid : ∀ w : List α,w.length≤L →
        Set.InjOn (ret M e c w) (X : Set J) ∧
        Set.InjOn (ret M e c v) ((X.image (ret M e c w)) : Set J)) :
    Invar M e c m {x,y} ∨ ((∀ u : List α,u.length≤k → ret M e c u x=x) ∧ Cell M e c k X) := by
  let B : Finset J:={x,y}
  have first (u : List α) (ul : u.length≤k) : ret M e c u x∈B := by
    exact trackCell M e c v x y xy hit x u (perm u ul) (by
      rw [←hole];exact (avoid u (by omega)).2)
  have after (w : List α) (wy : X.image (ret M e c w)=univ.erase y)
      (u : List α) (ul : u.length≤k) (cost : w.length+1+u.length≤L) : ret M e c u y∈B := by
    apply trackCell M e c v x y xy hit y u (perm u ul)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext i
      have step : M.evalFrom (e i) (w++[a])=e (ret M e c w i) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e i) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w i)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←wy,image_image,←fn]
    exact (avoid _ (by simp;omega)).2

  by_cases has : ∃ w : List α,w.length≤h ∧ X.image (ret M e c w)=univ.erase y
  · obtain ⟨w,wl,wy⟩:=has
    left
    apply OrbitWindow.reflect M e c m m le_rfl (fun _ len => perm _ (len.trans mk)) B
    intro i hi u hu
    change ret M e c u.val i∈B
    rcases mem_insert.mp hi with rfl|j
    · exact first u.val (hu.trans mk)
    rw [mem_singleton.mp j]
    exact after w wy u.val (hu.trans mk) (by omega)
  right
  apply fixedOrbit M reach e c onto x k h kh money perm X xc hole
  intro w wl i hi
  obtain ⟨inj,ok⟩:=avoid w (by omega)
  have sz : (X.image (ret M e c w)).card+1=Fintype.card J := by
    rwa [card_image_iff.mpr inj]
  have same : X.image (ret M e c w)=X :=
    ((omits xy _ hit _ sz ok).resolve_right (fun wy => has ⟨w,wl,wy⟩)).trans hole.symm
  exact same ▸ mem_image_of_mem (ret M e c w) hi

omit [Fintype Q] [DecidableEq Q] in
theorem outsideCell (M : DFA α Q) (e : J→Q) (c : Q→J) (k : ℕ)
    (x : J) (X : Finset J) (hole : X=univ.erase x)
    (fixed : ∀ u : List α,u.length≤k → ret M e c u x=x)
    (cell : Cell M e c k X) :
    ¬ OrbitWindow.Trans M e c k ∧ OrbitWindow.Two M e c k k := by
  let D:=action M e c k
  have path (i j : J) (same : i∈X ↔ j∈X) :
      ∃ w : List (Letter α k),D.evalFrom i w=j := by
    by_cases h : i∈X
    · exact cell.2.2.2 _ h _ (same.mp h)
    have n : j∉X:=fun t => h (same.mpr t)
    simp only [hole,mem_erase,mem_univ,and_true,not_not] at h n
    exact ⟨[],h.trans n.symm⟩
  have closed (U : Finset (Fin 11)) (s : WeightedBallGrowth.Stable D (fun g => g.val.length≤k) U)
      (i j : J) (hi : i∈U) (hj : j∉U) : ¬(i∈X ↔ j∈X) := by
    intro eq
    obtain ⟨w,rfl⟩:=path i j eq
    apply hj
    clear hj eq
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact s _ ih g g.property

  constructor
  · intro trans
    obtain ⟨j,hj⟩:=cell.1
    exact closed {x} (fun i hi u hu => by
      rw [mem_singleton.mp hi]
      exact mem_singleton.mpr (fixed u.val hu))
      x j (mem_singleton_self _) (by rw [hole] at hj;exact fun e => (mem_erase.mp hj).1 (mem_singleton.mp e))
      (by
        obtain ⟨w,eq⟩:=trans x j
        rw [←eq]
        clear eq hj
        induction w using List.reverseRecOn with
        | nil => exact Iff.rfl
        | append_singleton w g ih =>
          rw [DFA.evalFrom_of_append]
          exact ih.trans (cell.2.2.1 g.val g.property _).symm)
  intro U Y xn sub yp sx sy
  obtain ⟨i,hi⟩:=xn
  obtain ⟨j,hj,nj⟩:=not_subset.mp sub.2
  obtain ⟨t,nt⟩ : ∃ t,t∉Y:=by by_contra! h;exact yp (eq_univ_of_forall h)
  have a:=closed U sx i j hi nj
  have b:=closed Y sy i t (sub.1 hi) nt
  have z:=closed Y sy j t hj nt
  tauto


theorem switchOrCell (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : J) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (m k h L : ℕ) (mk : m≤k) (kh : k≤h) (hl : h+m+1≤L)
    (money : Fintype.card Q<11+2*k+h)
    (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    Invar M e c m {x,y} ∨ (¬ OrbitWindow.Trans M e c k ∧ OrbitWindow.Two M e c k k) := by
  have qi : Fintype.card J=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card J-1) (L+v.length+3):=by rw [qi];exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  rcases omits xy _ hit X xc inj with hole|hole
  · exact (orientedCell M reach a e c onto entry v x y xy hit m k h L mk kh hl money perm X xc hole avoid).imp_right
      (fun p => outsideCell M e c k x X hole p.1 p.2)
  rw [show ({x,y}:Finset J)={y,x} from pair_comm _ _]
  exact (orientedCell M reach a e c onto entry v y x xy.symm hit.symm m k h L mk kh hl money perm X xc hole avoid).imp_right
    (fun p => outsideCell M e c k y X hole p.1 p.2)

#print axioms orientedCell
#print axioms outsideCell
#print axioms switchOrCell
end LongReturns.Row56
