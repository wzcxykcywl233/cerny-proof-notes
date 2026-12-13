import PairCells

/-! Split the complement using the actual physical pool of the
collision pair, without needing a prescribed fixed radius. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem pairCellsOfPrice (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ)
    (price : Fintype.card Q+2<11+3*k+(pool c {x,y}).card) :
    ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  change Fintype.card Q+2<11+3*k+(pool c B).card at price
  have cap : (pool c S).card < S.card+3*k := by
    have eq : pool c S=(pool c B)ᶜ := by ext q;simp [pool,S]
    rw [eq,card_compl]
    omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]
  have miss : ¬∀ i∈S,∀ j∈S,∃ w : List (Letter α k),(action M e c k).evalFrom i w=j :=
    fun all => no ⟨sn,sp,si,all⟩
  push Not at miss
  obtain ⟨i,hi,j,hj,miss⟩:=miss
  let D:=action M e c k
  let A:=univ.filter (fun t => ∃ w : List (Letter α k), D.evalFrom i w=t)
  have ai : i∈A:=mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have aj : j∉A:=by
    intro h
    obtain ⟨w,eq⟩:=(mem_filter.mp h).2
    exact miss w eq
  have asub : A⊆S := by
    intro t ht
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    clear ht
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      exact (si g.val g.property _).mpr ih
  have ast : Invar M e c k A := by
    apply OrbitWindow.reflect M e c k k le_rfl perm
    intro t ht g _
    obtain ⟨w,rfl⟩:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  let C:=S\A
  have cst : Invar M e c k C:=by
    intro u ul t
    simp only [C,mem_sdiff,si u ul t,ast u ul t]
  have an : A.Nonempty:=⟨i,ai⟩
  have cn : C.Nonempty:=⟨j,mem_sdiff.mpr ⟨hj,aj⟩⟩
  have ap : A≠univ:=fun eq => aj (eq ▸ mem_univ _)
  have cp : C≠univ:=fun eq => (mem_sdiff.mp (show i∈C from eq ▸ mem_univ _)).2 ai
  have lab : A.card+C.card=S.card :=
    (Nat.add_comm _ _).trans (by rw [show C=S\A from rfl,card_sdiff_of_subset asub,Nat.sub_add_cancel (card_le_card asub)])
  have pools : (pool c A).card+(pool c C).card=(pool c S).card := by
    have pc : pool c C=pool c S\pool c A:=by ext q;simp [pool,C]
    have ps : pool c A⊆pool c S := fun q h =>
      mem_filter.mpr ⟨mem_univ _,asub (mem_filter.mp h).2⟩
    rw [Nat.add_comm,pc,card_sdiff_of_subset ps,Nat.sub_add_cancel (card_le_card ps)]
  have pa:=grow M reach e c ei onto A an ap k ast
  have pc:=grow M reach e c ei onto C cn cp k cst
  refine ⟨A,C,⟨an,ap,ast,tightOrbit M reach e c ei onto k k le_rfl perm A ap ast (by omega)⟩,
    ⟨cn,cp,cst,tightOrbit M reach e c ei onto k k le_rfl perm C cp cst (by omega)⟩,
    lab.trans sc,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),?_⟩
  exact union_sdiff_of_subset asub

theorem oneByPool (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (st : Invar M e c k {x,y})
    (price : Fintype.card Q+2<11+2*k+(pool c {x,y}).card) :
    Cell M e c k ({x,y} : Finset (Fin 11))ᶜ := by
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  change Fintype.card Q+2<11+2*k+(pool c B).card at price
  have cap : (pool c S).card < S.card+2*k := by
    have eq : pool c S=(pool c B)ᶜ := by ext q;simp [pool,S]
    rw [eq,card_compl]
    omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]
  exact ⟨sn,sp,si,tightOrbit M reach e c ei onto k k le_rfl perm S sp si (by omega)⟩

#print axioms pairCellsOfPrice
#print axioms oneByPool
end LongReturns.Window55
