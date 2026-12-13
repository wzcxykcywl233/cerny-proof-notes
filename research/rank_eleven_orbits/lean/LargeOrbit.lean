import Thirds
import SplitLabels

/-! If three pools already exhaust the physical states (up to fewer
than l), none of their label sets can break into smaller orbits at l.
No hypothesis on the alphabet size or the number of labels is required. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

theorem tightOrbit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U : Finset I) (proper : U≠univ) (inv : Invar M e c k U)
    (cap : (pool c U).card < U.card+k+l) :
    ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  classical
  intro i hi j hj
  let D := action M e c l
  let X := univ.filter (fun x => ∃ w : List (Letter α l),D.evalFrom i w=x)
  have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : X⊆U := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (inv g.val (g.property.trans lk) _).mpr ih
  have short : Invar M e c l X := by
    apply OrbitWindow.reflect M e c l l le_rfl (fun _ h => perm _ (h.trans lk))
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have eq : X=U := by
    by_contra ne
    exact no_split M reach e c ei onto l k lk U X ⟨i,xi⟩
      (ssubset_of_subset_of_ne sub ne) proper inv short cap
  exact (mem_filter.mp (show j∈X by rw [eq];exact hj)).2

/-- A nested pair of proper nonempty invariant sets at radius k partitions
the labels into three cells. All three cells are orbits at radius l. -/
theorem threeTight (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<Fintype.card I+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (X Y : Finset I) (xn : X.Nonempty) (xy : X⊂Y) (yp : Y≠univ)
    (xi : Invar M e c k X) (yi : Invar M e c k Y) :
    ∀ U : Finset I, U=X ∨ U=Y\X ∨ U=Yᶜ →
      U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  classical
  have sub := xy.le
  have yn := xn.mono sub
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => sub (eq ▸ mem_univ i)))
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr xy.2
  have dp : Y\X≠univ := fun eq =>
    yp (eq_univ_of_forall (fun i => sdiff_subset (show i∈Y\X from eq ▸ mem_univ i)))
  have zn : Yᶜ.Nonempty := by
    by_contra! h
    apply yp
    simpa using congrArg (fun T : Finset I => Tᶜ) h
  have zp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := yn
    exact fun h => mem_compl.mp (show i∈Yᶜ by rw [h];exact mem_univ _) hi
  have di : Invar M e c k (Y\X) := by intro w wl i;simp only [mem_sdiff,yi w wl i,xi w wl i]
  have zi : Invar M e c k Yᶜ := by intro w wl i;simp only [mem_compl,yi w wl i]
  have a := grow M reach e c ei onto X xn xp k xi
  have b := grow M reach e c ei onto (Y\X) dn dp k di
  have d := grow M reach e c ei onto Yᶜ zn zp k zi
  have ps : pool c X⊆pool c Y := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have ds : pool c (Y\X)=pool c Y\pool c X := by ext q;simp [pool]
  have zs : pool c Yᶜ=(pool c Y)ᶜ := by ext q;simp [pool]
  have dc : (Y\X).card=Y.card-X.card := card_sdiff_of_subset sub
  have pc : (pool c (Y\X)).card=(pool c Y).card-(pool c X).card :=
    ds ▸ card_sdiff_of_subset ps
  have zc := card_compl Y
  have qc : (pool c Yᶜ).card=Fintype.card Q-(pool c Y).card := by rw [zs,card_compl]
  have nx:=card_le_card sub
  have ny:=Y.card_le_univ
  have px:=card_le_card ps
  have py:=(pool c Y).card_le_univ
  have take (U : Finset I) (un : U.Nonempty) (up : U≠univ) (ui : Invar M e c k U)
      (cap : (pool c U).card < U.card+k+l) :
      U.Nonempty ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j :=
    ⟨un,up,fun w h => ui w (h.trans lk),tightOrbit M reach e c ei onto l k lk perm U up ui cap⟩
  rintro U (rfl|rfl|rfl)
  · exact take _ xn xp xi (by omega)
  · exact take _ dn dp di (by omega)
  · exact take _ zn zp zi (by omega)

theorem largeOrbitAt (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<Fintype.card I+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ U : Finset I, Fintype.card I≤3*U.card ∧ U≠univ ∧ Invar M e c l U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α l), (action M e c l).evalFrom i w=j := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk size perm X Y xn xy yp xi yi
  have existsBig : ∃ U : Finset I,(U=X ∨ U=Y\X ∨ U=Yᶜ) ∧ Fintype.card I≤3*U.card := by
    by_cases hx : Fintype.card I≤3*X.card
    · exact ⟨X,Or.inl rfl,hx⟩
    by_cases hd : Fintype.card I≤3*(Y\X).card
    · exact ⟨Y\X,Or.inr (Or.inl rfl),hd⟩
    have dc : (Y\X).card=Y.card-X.card := card_sdiff_of_subset xy.le
    have zc := card_compl Y
    have nx:=card_le_card xy.le
    have ny:=Y.card_le_univ
    exact ⟨Yᶜ,Or.inr (Or.inr rfl),by omega⟩
  obtain ⟨U,which,large⟩:=existsBig
  exact ⟨U,large,(tight U which).2⟩

theorem largeOrbit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (pos : 1≤k) (size : Fintype.card Q≤11+3*k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ U : Finset (Fin 11),4≤U.card ∧ U≠univ ∧ Invar M e c 1 U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α 1), (action M e c 1).evalFrom i w=j := by
  obtain ⟨U,big,rest⟩:=largeOrbitAt M reach e c ei onto 1 k pos
    (by rw [Fintype.card_fin];omega) perm multi
  rw [Fintype.card_fin] at big
  exact ⟨U,by omega,rest⟩
#print axioms threeTight
#print axioms largeOrbitAt
#print axioms largeOrbit
end LongReturns.Window55

