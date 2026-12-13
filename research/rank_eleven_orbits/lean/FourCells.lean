import ThreeCells

/-! A four-cell refinement. When there is room for four physical
pools but not for a split at radius l in any one of those four pools,
three invariant cells are either orbits at k or refine to a large
proper orbit already at l. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private def Part55 (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ) (U : Finset (Fin 11)) : Prop :=
  U.Nonempty ∧ U≠univ ∧ Invar M e c k U

private def Four (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ) : Prop :=
  ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ A.card+B.card+C.card+D.card=11 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D

private theorem splitOne (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+4*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (U V W : Finset (Fin 11)) (cu : Part55 M e c k U) (cv : Part55 M e c k V) (cw : Part55 M e c k W)
    (labels : U.card+V.card+W.card=11)
    (states : (pool c U).card+(pool c V).card+(pool c W).card=Fintype.card Q)
    (cover : ∀ i,i∈U ∨ i∈V ∨ i∈W)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (no : ¬Four M e c l) :
    ∀ i∈U,∀ j∈U,∃ w : List (Letter α k), (action M e c k).evalFrom i w=j := by
  classical
  intro i hi j hj
  let D := action M e c k
  let Z := univ.filter (fun x => ∃ w : List (Letter α k),D.evalFrom i w=x)
  by_contra missing
  have zi : i∈Z := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have sub : Z⊆U := by
    intro z hz
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    clear hz
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (cu.2.2 g.val g.property _).mpr ih
  have short : Invar M e c k Z := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro z hz g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have jz : j∉Z := fun h => missing (mem_filter.mp h).2
  have cz : Part55 M e c k Z := ⟨⟨i,zi⟩,fun he => jz (he ▸ mem_univ _),short⟩
  let Y := U\Z
  have cy : Part55 M e c k Y := by
    refine ⟨⟨j,mem_sdiff.mpr ⟨hj,jz⟩⟩,?_,?_⟩
    · exact fun he => (mem_sdiff.mp (show i∈U\Z from (show i∈Y from he ▸ mem_univ _))).2 zi
    · intro w wl a
      simp only [Y,mem_sdiff,cu.2.2 w wl a,short w wl a]
  have ps : pool c Z⊆pool c U := by
    intro q h
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have ys : pool c Y=pool c U\pool c Z := by ext q;simp [Y,pool]
  have labs : Y.card+Z.card=U.card :=
    (congrArg (·+Z.card) (card_sdiff_of_subset sub)).trans (Nat.sub_add_cancel (card_le_card sub))
  have pools : (pool c Y).card+(pool c Z).card=(pool c U).card := by
    rw [ys,card_sdiff_of_subset ps,Nat.sub_add_cancel (card_le_card ps)]
  have price (T : Finset (Fin 11)) (ct : Part55 M e c k T) :=
    grow M reach e c ei onto T ct.1 ct.2.1 k ct.2.2
  have tight (T : Finset (Fin 11)) (ct : Part55 M e c k T)
      (h : (pool c T).card<T.card+k+l) : Cell M e c l T :=
    ⟨ct.1,ct.2.1,fun w wl => ct.2.2 w (wl.trans lk),
      tightOrbit M reach e c ei onto l k lk perm T ct.2.1 ct.2.2 h⟩
  have pV:=price V cv
  have pW:=price W cw
  have pY:=price Y cy
  have pZ:=price Z cz
  have sV:=tight V cv (by omega)
  have sW:=tight W cw (by omega)
  have sY:=tight Y cy (by omega)
  have sZ:=tight Z cz (by omega)
  apply no
  refine ⟨Z,Y,V,W,sZ,sY,sV,sW,?_,by omega,?_,uv.mono_left sub,uw.mono_left sub,
    uv.mono_left sdiff_subset,uw.mono_left sdiff_subset,vw⟩
  · intro x
    have := cover x
    simp only [Y,mem_sdiff]
    tauto
  · exact disjoint_left.mpr (fun _ hz hy => (mem_sdiff.mp hy).2 hz)

theorem fourCellsAt (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+4*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    (∃ X Y : Finset (Fin 11), X.Nonempty ∧ X⊂Y ∧ Y≠univ ∧ ∀ U : Finset (Fin 11),U=X ∨ U=Y\X ∨ U=Yᶜ →
      U.Nonempty ∧ U≠univ ∧ Invar M e c k U ∧
      ∀ i∈U,∀ j∈U,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j) ∨
    (∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ A.card+B.card+C.card+D.card=11 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D) := by
  classical
  by_cases large : Four M e c l
  · exact Or.inr large
  left
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have sub := xy.le
  have yn := xn.mono sub
  have xp : X≠univ := fun eq => yp (eq_univ_of_forall (fun i => sub (eq ▸ mem_univ i)))
  have dn : (Y\X).Nonempty := sdiff_nonempty.mpr xy.2
  have dp : Y\X≠univ := fun eq =>
    yp (eq_univ_of_forall (fun i => sdiff_subset (show i∈Y\X from eq ▸ mem_univ i)))
  have zn : Yᶜ.Nonempty := by
    by_contra! h
    apply yp
    simpa using congrArg (fun T : Finset (Fin 11) => Tᶜ) h
  have zp : Yᶜ≠univ := by
    obtain ⟨i,hi⟩ := yn
    exact fun h => mem_compl.mp (show i∈Yᶜ by rw [h];exact mem_univ _) hi
  have di : Invar M e c k (Y\X) := by intro w wl i;simp only [mem_sdiff,yi w wl i,xi w wl i]
  have zi : Invar M e c k Yᶜ := by intro w wl i;simp only [mem_compl,yi w wl i]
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
  rw [Fintype.card_fin] at ny zc
  have all (i : Fin 11) : i∈X ∨ i∈Y\X ∨ i∈Yᶜ := by
    simp only [mem_sdiff,mem_compl]
    tauto
  have xd : Disjoint X (Y\X) := disjoint_left.mpr (fun _ hx hd => (mem_sdiff.mp hd).2 hx)
  have xz : Disjoint X Yᶜ := disjoint_left.mpr (fun _ hx hz => (mem_compl.mp hz) (sub hx))
  have dz : Disjoint (Y\X) Yᶜ := disjoint_left.mpr (fun _ hd hz => (mem_compl.mp hz) (mem_sdiff.mp hd).1)
  have take:=splitOne M reach e c ei onto l k lk size perm
  have cx : Part55 M e c k X := ⟨xn,xp,xi⟩
  have cd : Part55 M e c k (Y\X) := ⟨dn,dp,di⟩
  have cz : Part55 M e c k Yᶜ := ⟨zn,zp,zi⟩
  refine ⟨X,Y,xn,xy,yp,?_⟩
  rintro U (rfl|rfl|rfl)
  · exact ⟨xn,xp,xi,take _ _ _ cx cd cz (by omega) (by omega) all xd xz dz large⟩
  · exact ⟨dn,dp,di,take _ _ _ cd cx cz (by omega) (by omega)
      (fun i => by have := all i;tauto) xd.symm dz xz large⟩
  · exact ⟨zn,zp,zi,take _ _ _ cz cx cd (by omega) (by omega)
      (fun i => by have := all i;tauto) xz.symm dz.symm xd large⟩
#print axioms fourCellsAt
end LongReturns.Window55
