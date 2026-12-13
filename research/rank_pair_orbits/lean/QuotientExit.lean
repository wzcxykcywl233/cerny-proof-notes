import BallCuts

/-! The third cell outside a stable pair forces quick exit from every cut. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


private def Piece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (k : ℕ)
    (S : Finset (Fin 11)) := S.Nonempty ∧ S≠univ ∧ Invar M e c k S


omit [Fintype Q] [DecidableEq Q] in
private theorem breakPiece (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : Piece M e c k S) (no : ¬Cell M e c k S) :
    ∃ A C : Finset (Fin 11), Piece M e c k A ∧ Piece M e c k C ∧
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


private theorem pricePiece (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (S : Finset (Fin 11)) (ps : Piece M e c k S)
    (bound : (ball M e S k).card<S.card+2*k) :
    Cell M e c k S := by
  by_contra no
  obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakPiece M e c k perm S ps no
  have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
  have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
  have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
  omega

set_option maxHeartbeats 1600000 in
theorem pairOrAll (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k H : ℕ) (lk : l≤k) (kh : k≤H) (size : Fintype.card Q<11+3*k+l+H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    (∀ U : Finset (Fin 11),U.Nonempty → U≠univ →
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
    obtain ⟨A,C,pa,pc,sz,dis,un⟩:=breakPiece M e c k perm S ⟨sn,sp,si⟩ no
    have balls:=ballSum M e c k pa.2.2 pc.2.2 dis un
    have ga:=growBall M reach e c ei onto k A pa.1 pa.2.1 pa.2.2
    have gc:=growBall M reach e c ei onto k C pc.1 pc.2.1 pc.2.2
    exact ⟨A,C,pricePiece M reach e c ei onto k perm A pa (by omega),
      pricePiece M reach e c ei onto k perm C pc (by omega),sz.trans sc,dis,un⟩
  right
  intro U un up
  by_contra! bad
  have bound:=cutCapacity M reach e c onto k H kh perm U un up bad
  have total : (ball M e B k).card+(ball M e S k).card=(ball M e univ k).card:=
    ballSum M e c k st si disjoint_compl_right (union_compl B)
  omega

theorem pairOrExit (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k H : ℕ) (lk : l≤k) (kh : k≤H) (size : Fintype.card Q<11+3*k+l+H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (x y : Fin 11) (ne : x≠y) (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ) :
    (∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ) ∨
    (∀ U : Finset (Fin 11),U.Nonempty → U≠univ → (x∈U ↔ y∈U) →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U) := by
  rcases pairOrAll M reach e c ei onto l k H lk kh size perm x y ne fx st no with p|all
  · exact Or.inl p
  exact Or.inr (fun U un up _ => all U un up)

#print axioms pairOrAll
#print axioms pairOrExit
end LongReturns.Window55
