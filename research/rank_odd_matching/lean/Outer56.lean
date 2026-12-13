import Degree

/-! An outside vertex must meet both independent halves obtained by
deleting any one of its neighbours in the exceptional graph. -/
namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1400000 in
theorem outer56 {I : Type} [DecidableEq I] [Fintype I]
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 3≤k) (X : Finset I) (xc : X.card=2*k+1)
    (cap : ∀ Y : Finset I,Independent R Y → Y.card≤k)
    (avoid : Miss R k X) (x : I) (out : x∉X) : 3≤(nbr R X x).card := by
  classical
  have inside (Y : Finset I) (_ : Y⊆X) (h : Independent R Y) := cap Y h
  have meet (Y : Finset I) (s : Y⊆X) (c : Y.card=k) (h : Independent R Y) :
      ∃ p∈Y,R x p := by
    by_contra! no
    have big := cap (insert x Y) (by
      intro i hi j hj d
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (d rfl).elim
      · exact no j b
      · exact fun e => no i a (sym _ _ e)
      · exact h _ a _ b d)
    rw [card_insert_of_notMem (fun m => out (s m)),c] at big
    omega
  have pos : X.Nonempty := card_pos.mp (by omega)
  have deg := (regular R sym refl k (by omega) X pos xc.le inside avoid).2
  obtain ⟨z,hz⟩ := pos
  obtain ⟨Y,ys,yc,yi,_,_⟩ := avoid z hz z hz (refl _)
  obtain ⟨y,hy,xy⟩ := meet Y ys yc yi
  have yx := ys hy
  have nn (i j : I) : j∈nbr R X i ↔ j∈X ∧ R i j := by simp [nbr]
  have count : ((nbr R X y).erase y).card=2 := by
    rw [card_erase_of_mem ((nn _ _).mpr ⟨yx,refl y⟩),deg y yx]
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<((nbr R X y).erase y).card by omega)
  have pair : ({a,b} : Finset I)=(nbr R X y).erase y :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair ab,count])
  obtain ⟨ax,ya⟩ := (nn _ _).mp (mem_erase.mp ha).2
  obtain ⟨bx,yb⟩ := (nn _ _).mp (mem_erase.mp hb).2
  obtain ⟨A,asub,ac,ai,yao,ao⟩ := avoid y yx a ax ya
  obtain ⟨B,bsub,bc,bi,ybo,bo⟩ := avoid y yx b bx yb
  have dis : Disjoint A B := by
    by_contra bad
    have lower := strictHall R sym refl k X inside avoid (A∩B)
      (inter_subset_left.trans asub)
      (fun i hi j hj => ai i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
      (not_disjoint_iff_nonempty_inter.mp bad)
    have sub : extN R X (A∩B) ⊆ (X\(A∪B)).erase y := by
      intro t ht
      obtain ⟨tx,i,hi,d,e⟩ := (edges _ _ _ _).mp ht
      obtain ⟨ia,ib⟩ := mem_inter.mp hi
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨tx,?_⟩⟩
      · intro h
        subst t
        have u : i∈({a,b} : Finset I) := by
          rw [pair]
          exact mem_erase.mpr ⟨d,(nn _ _).mpr ⟨asub ia,sym _ _ e⟩⟩
        rcases mem_insert.mp u with rfl|ib'
        · exact ao ia
        · exact bo (mem_singleton.mp ib' ▸ ib)
      · intro m
        rcases mem_union.mp m with ta|tb
        · exact ai _ ia _ ta d e
        · exact bi _ ib _ tb d e
    have upper := card_le_card sub
    have absent : y∈X\(A∪B) := mem_sdiff.mpr ⟨yx,by simp [yao,ybo]⟩
    rw [card_erase_of_mem absent,card_sdiff_of_subset (union_subset asub bsub)] at upper
    have eq := card_union_add_card_inter A B
    omega
  obtain ⟨u,ua,xu⟩ := meet A asub ac ai
  obtain ⟨v,vb,xv⟩ := meet B bsub bc bi
  have sub : ({y,u,v} : Finset I) ⊆ nbr R X x :=
    insert_subset ((nn _ _).mpr ⟨yx,xy⟩) (insert_subset ((nn _ _).mpr ⟨asub ua,xu⟩)
      (singleton_subset_iff.mpr ((nn _ _).mpr ⟨bsub vb,xv⟩)))
  have ne : u≠v := fun e => disjoint_left.mp dis ua (e.symm ▸ vb)
  have miss : y∉({u,v} : Finset I) := by
    intro h
    rcases mem_insert.mp h with rfl|eq
    · exact yao ua
    · exact ybo ((mem_singleton.mp eq).symm ▸ vb)
  have result := card_le_card sub
  rw [card_insert_of_notMem miss,card_pair ne] at result
  exact result

#print axioms outer56
end LongReturns.Seven56
