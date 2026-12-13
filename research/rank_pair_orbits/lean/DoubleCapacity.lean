import BallCuts

/-! A cut respecting the collision pair is a quotient cut. If all
short returns preserve both one-hole sets, every such forward closed
cut is backward closed as well. Its two sides both consume capacity. -/
namespace LongReturns.SplitWindow
open Finset OrbitWindow SaturatedRows
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

theorem doubleCutCapacity (M : DFA α Q) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (k H : ℕ) (kh : k≤H) (X : Finset I) (xn : X.Nonempty) (xp : X≠univ)
    (xi : Invar M e c H X) :
    (ball M e univ k).card+2*(H-k)≤Fintype.card Q := by
  have yi : Invar M e c H Xᶜ := by intro w wl i;simp only [mem_compl,xi w wl i]
  have yn : Xᶜ.Nonempty := by
    obtain ⟨i,out⟩ : ∃ i,i∉X := by by_contra! all;exact xp (eq_univ_of_forall all)
    exact ⟨i,mem_compl.mpr out⟩
  have yp : Xᶜ≠univ := by
    obtain ⟨i,hi⟩:=xn
    intro eq
    exact mem_compl.mp (show i∈Xᶜ from eq ▸ mem_univ _) hi
  have gx:=growAgain M reach e c onto k H kh X xn xp xi
  have gy:=growAgain M reach e c onto k H kh Xᶜ yn yp yi
  have low:=ballSum M e c k (X:=X) (Y:=Xᶜ) (fun w h => xi w (h.trans kh))
    (fun w h => yi w (h.trans kh)) disjoint_compl_right (union_compl X)
  have top:=ballSum M e c H xi yi disjoint_compl_right (union_compl X)
  have cap:=(ball M e univ H).card_le_univ
  omega

theorem reflectHoles (f : I→I) (x y : I) (ne : x≠y)
    (pres : ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image f=univ.erase z')
    (U : Finset I) (same : x∈U ↔ y∈U) (closed : ∀ i∈U,f i∈U) :
    ∀ i,f i∈U ↔ i∈U := by
  intro i
  refine ⟨?_,closed i⟩
  intro hi
  obtain ⟨z,hz,iz⟩ : ∃ z∈({x,y}:Finset I), i≠z := by
    by_cases eq : i=x
    · exact ⟨y,by simp,eq ▸ ne⟩
    exact ⟨x,by simp,eq⟩
  obtain ⟨t,ht,image⟩:=pres z hz
  have inj : Set.InjOn f ((univ.erase z : Finset I) : Set I) := by
    apply card_image_iff.mp
    rw [image,card_erase_of_mem (mem_univ t),card_erase_of_mem (mem_univ z)]
  have equal : z∈U ↔ t∈U := by
    simp only [mem_insert,mem_singleton] at hz ht
    grind
  have place (j : I) (jz : j≠z) : f j≠t := by
    have h : f j∈(univ.erase z).image f := mem_image_of_mem _ (mem_erase.mpr ⟨jz,mem_univ _⟩)
    rw [image] at h
    exact (mem_erase.mp h).1
  have sub : U.erase z⊆univ.erase z := erase_subset_erase _ (subset_univ U)
  have onto : (U.erase z).image f=U.erase t := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
      obtain ⟨jz,ju⟩:=mem_erase.mp hj
      exact mem_erase.mpr ⟨place j jz,closed j ju⟩
    rw [card_image_iff.mpr (inj.mono (show (U.erase z : Set I)⊆↑(univ.erase z) from sub))]
    by_cases hz : z∈U
    · rw [card_erase_of_mem hz,card_erase_of_mem (equal.mp hz)]
    rw [erase_eq_of_notMem hz,erase_eq_of_notMem (mt equal.mpr hz)]
  have pre : f i∈(U.erase z).image f := by rw [onto];exact mem_erase.mpr ⟨place i iz,hi⟩
  obtain ⟨j,hj,eq⟩:=mem_image.mp pre
  have ji : j=i := inj (sub hj) (mem_erase.mpr ⟨iz,mem_univ _⟩) eq
  exact ji ▸ (mem_erase.mp hj).2

#print axioms doubleCutCapacity
#print axioms reflectHoles
end LongReturns.SplitWindow

namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


private def DoublePiece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (S : Finset (Fin 11)) := S.Nonempty ∧ S≠univ ∧ Invar M e c k S


omit [Fintype Q] [DecidableEq Q] in
private theorem breakDoublePiece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : DoublePiece M e c k S) (no : ¬Cell M e c k S) :
    ∃ A C : Finset (Fin 11), DoublePiece M e c k A ∧ DoublePiece M e c k C ∧
      A.card+C.card=S.card ∧
      Disjoint A C ∧ A ∪ C=S := by
  classical
  obtain ⟨sn,sp,si⟩:=ps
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
  exact ⟨A,C,⟨an,ap,ast⟩,⟨cn,cp,cst⟩,lab,disjoint_left.mpr (fun _ h z => (mem_sdiff.mp z).2 h),
    union_sdiff_of_subset asub⟩


private theorem priceDoublePiece (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : DoublePiece M e c k S)
    (bound : (ball M e S k).card<S.card+2*k) :
    Cell M e c k S := by
  by_contra no
  obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ps no
  have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
  have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
  have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
  omega

set_option maxHeartbeats 1600000 in
theorem pairOrDoubleExit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k H : ℕ) (lk : l≤k) (kh : k≤H) (size : Fintype.card Q<11+2*k+l+2*H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ)
    (pres : ∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset (Fin 11)),
      ∃ z'∈({x,y}:Finset (Fin 11)), (univ.erase z).image (ret M e c u)=univ.erase z') :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    (∀ U : Finset (Fin 11),U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U) := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have ss : Invar M e c l {x} := by
    intro u ul i
    simp only [mem_singleton]
    exact ⟨fun h => perm _ (ul.trans lk) (h.trans (fx u ul).symm),fun h => h ▸ fx u ul⟩
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]

  have sy : Invar M e c l {y} := by
    have eq : ({y} : Finset (Fin 11))=B\{x} := by
      ext i
      simp only [B,mem_insert,mem_singleton,mem_sdiff]
      grind
    rw [eq]
    intro u ul i
    simp only [mem_sdiff,ss u ul i,B,st u (ul.trans lk) i]
  have price : B.card+k+l≤(ball M e B k).card := by
    have op (i : Fin 11) : ({i} : Finset (Fin 11))≠univ:=by
      intro eq
      have h:=congrArg Finset.card eq
      rw [card_singleton,card_univ,Fintype.card_fin] at h
      omega
    have gx:=growBall M reach e c ei onto l {x} (singleton_nonempty _) (op _) ss
    have gy:=growBall M reach e c ei onto l {y} (singleton_nonempty _) (op _) sy
    rw [card_singleton] at gx gy
    have gxy:=ballSum M e c l ss sy (by simp [ne]) (show ({x}:Finset (Fin 11))∪{y}=B by simp [B])
    have bg:=growAgain M reach e c onto l k lk B ⟨x,mem_insert_self _ _⟩ bp st
    omega
  by_cases cap : (ball M e S k).card<S.card+3*k
  · left
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,priceDoublePiece M reach e c ei onto k perm A pa (by omega),
      priceDoublePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  intro U un up same
  by_contra! bad
  have ui : Invar M e c H U := by
    intro w wl
    exact reflectHoles _ x y ne (pres w wl) U same (fun i hi => bad i hi w wl)
  have bound:=doubleCutCapacity M reach e c onto k H kh U un up ui
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega

set_option maxHeartbeats 1600000 in
theorem freeLower (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    11+4*k≤(ball M e univ k).card := by
  classical
  let B : Finset (Fin 11):={x,y}
  let S:=Bᶜ
  have bc : B.card=2:=card_pair ne
  have sc : S.card=9:=by rw [show S=Bᶜ from rfl,card_compl,Fintype.card_fin,bc]
  have bp : B≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at bc;omega
  have sn : S.Nonempty:=card_pos.mp (by omega)
  have sp : S≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sc;omega
  have si : Invar M e c k S := by
    intro w wl t
    simp only [S,mem_compl,B,st w wl t]

  have price:=growBall M reach e c ei onto k B ⟨x,mem_insert_self _ _⟩ bp st
  by_cases cap : (ball M e S k).card<S.card+3*k
  · left
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakDoublePiece M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,priceDoublePiece M reach e c ei onto k perm A pa (by omega),
      priceDoublePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega

#print axioms freeLower
#print axioms pairOrDoubleExit
end LongReturns.Window55
