import CombinedRows
import FirstGate

/-! A hard (r-1)-set projected through a defect-one return has only two possible holes. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem omits {x y : I} (xy : x≠y) (f : I→I) (hit : f x=f y)
    (Z : Finset I) (sz : Z.card+1=Fintype.card I) (avoid : Set.InjOn f (Z : Set I)) :
    Z=univ.erase x ∨ Z=univ.erase y := by
  have loss (a : I) (ha : a∉Z) : Z=univ.erase a := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun eq => ha (eq ▸ hi),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  by_cases hx : x∈Z
  · exact .inr (loss y (fun hy => xy (avoid hx hy hit)))
  exact .inl (loss x hx)

theorem fullExcept (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q)) (v : List α) (L : ℕ)
    (lo : 3 ≤ Fintype.card I)
    (fail : ¬PairIn M (Fintype.card I-1) (L+v.length+3)) :
    ∃ X : Finset I, X.card+1=Fintype.card I ∧ Set.InjOn (ret M e c v) (X : Set I) ∧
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
  refine ⟨X,card,ri v (by omega),?_⟩
  intro w wl
  refine ⟨ri w (by omega),?_⟩
  intro i hi j hj h
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hi
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hj
  refine congrArg (ret M e c w) (injX ((w++[a])++(v++[a])) (by simp;omega) hs ht ?_)
  simp only [DFA.evalFrom_of_append _ _ (w++[a]) (v++[a]),act,h]

#print axioms fullExcept
end LongReturns.Row56
/- Escape with two fronts of dimension growth when the collision pair
is invariant and a short return exchanges its two vertices. -/
namespace LongReturns.Row56
open Finset ChromaticFive OrbitWindow SaturatedRows Module
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1200000 in
theorem switchPair (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k : ℕ) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (st : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I))
    (t : List α) (tk : t.length<k) (swap : ret M e c t x=y)
    (L : ℕ) (kl : k≤L) (money : Fintype.card Q+t.length+1<L+k+Fintype.card I) :
    PairIn M (Fintype.card I-1) (L+v.length+3) := by
  by_contra fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L lo fail
  let S := ({x,y} : Finset I)ᶜ
  have sc : S.card=Fintype.card I-2 := by rw [card_compl,card_pair xy]
  have pos : S.Nonempty:=card_pos.mp (by omega)
  have xo : x∉S:=by simp [S]
  have yo : y∉S:=by simp [S]
  have inv (w : List α) (h : w.length≤k) (i : I) : ret M e c w i∈S ↔ i∈S := by
    simp only [S,mem_compl,st w h i]
  have ti := perm t tk.le
  have rev : ret M e c t y=x := by
    have p:=(st t tk.le y).mpr (by simp)
    rcases mem_insert.mp p with h|h
    · exact h
    exact (xy (ti (swap.trans (mem_singleton.mp h).symm))).elim
  let T:=t++[a]
  have len : T.length=t.length+1:=by simp [T]
  have act (i : I) : M.evalFrom (e i) T=e (ret M e c t i) := by
    rw [show T=t++[a] from rfl,DFA.evalFrom_of_append]
    exact entry _
  have init : k-T.length+1+k+1≤finrank ℚ (W M (block e X) k) := by
    rcases omits xy _ hit X xc inj with hole|hole
    · have eq : X=insert y S := by
        rw [hole];ext i;simp [S];grind
      rw [eq]
      exact doubleGrowth M reach e c x y xy S pos xo yo k perm inv T (by omega) _ ti
        (fun i h => (inv t tk.le i).mpr h) act rev
    · have eq : X=insert x S := by
        rw [hole];ext i;simp [S];grind
      rw [eq]
      exact doubleGrowth M reach e c y x xy.symm S pos yo xo k perm inv T (by omega) _ ti
        (fun i h => (inv t tk.le i).mpr h) act swap
  have endp : k-T.length+1+k+1+(L-k)+S.card≤Fintype.card Q := by
    apply counts M hs e c onto S X pos ⟨x,xo⟩ (by omega) k L _ kl init
    intro w wl
    obtain ⟨wi,hw⟩:=avoid w wl
    refine ⟨wi,?_⟩
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I := by rwa [card_image_iff.mpr wi]
    rcases omits xy _ hit _ sz hw with hole|hole
    · intro i hi
      change i∈X.image (ret M e c w)
      rw [hole]
      exact mem_erase.mpr ⟨fun eq => xo (eq ▸ hi),mem_univ _⟩
    · intro i hi
      change i∈X.image (ret M e c w)
      rw [hole]
      exact mem_erase.mpr ⟨fun eq => yo (eq ▸ hi),mem_univ _⟩
  omega

theorem switchPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (lo : 3≤Fintype.card I)
    (v : List α) (x y : I) (xy : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k h : ℕ) (hk : h<k) (perm : ∀ w : List α,w.length≤k → Function.Injective (ret M e c w))
    (st : ∀ w : List α,w.length≤k → ∀ i,ret M e c w i∈({x,y} : Finset I) ↔ i∈({x,y} : Finset I))
    (join : ∃ w : List (Letter α h),(action M e c h).evalFrom x w=y) :
    PairIn M (Fintype.card I-1) (max k (Fintype.card Q+h+2-Fintype.card I-k)+v.length+3) := by
  have move : ∃ t : List α,t.length≤h ∧ ret M e c t x=y := by
    by_contra! no
    obtain ⟨w,hw⟩:=join
    have fix (t : Letter α h) : (action M e c h).step x t=x := by
      have z:=(st t.val (t.property.trans hk.le) x).mpr (by simp)
      exact (mem_insert.mp z).resolve_right (fun eq => no t.val t.property (mem_singleton.mp eq))
    have all (v : List (Letter α h)) : (action M e c h).evalFrom x v=x := by
      induction v with
      | nil => rfl
      | cons t ts ih => rw [DFA.evalFrom_cons,fix]; exact ih
    exact xy ((all w).symm.trans hw)
  obtain ⟨t,tl,swap⟩:=move
  exact switchPair M hs reach a e c onto entry lo v x y xy hit k perm st t
    (by omega) swap _ (by omega) (by omega)

#print axioms switchPair
#print axioms switchPrice
end LongReturns.Row56
