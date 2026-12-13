import SplitEleven
import SplitLabels

/-! A triangle-free obstruction on an orbit of size six can be
two-coloured after paying for only three short returns. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitWindow
variable {α Q I : Type} [DecidableEq I]

/-- A graph with no triangle on six vertices has an independent triple. -/
theorem independentTriple (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (free : ∀ i j k,R i j → R i k → ¬R j k)
    (U : Finset I) (uc : U.card=6) :
    ∃ S : Finset I,S⊆U ∧ S.card=3 ∧ ∀ i∈S,∀ j∈S,¬R i j := by
  classical
  have irrefl (i) : ¬R i i := fun h => free _ _ _ h h h
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
  let N:=U.filter (R x)
  have sub : N⊆U := filter_subset _ _
  by_cases big : 3≤N.card
  · obtain ⟨S,ss,size⟩:=exists_subset_card_eq big
    exact ⟨S,ss.trans sub,size,fun i hi j hj =>
      free x i j (mem_filter.mp (ss hi)).2 (mem_filter.mp (ss hj)).2⟩
  let T:=(U\N).erase x
  have mem : x∈U\N:=mem_sdiff.mpr ⟨hx,fun h => irrefl x (mem_filter.mp h).2⟩
  have high : 3≤T.card:=by rw [show T=(U\N).erase x from rfl,card_erase_of_mem mem,
    card_sdiff_of_subset sub];omega
  have miss : ∃ i∈T,∃ j∈T,i≠j ∧ ¬R i j := by
    by_contra! full
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<T.card by omega)
    have tc : 2≤(T.erase i).card:=by rw [card_erase_of_mem hi];omega
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<(T.erase i).card by omega)
    obtain ⟨k,hk⟩:=card_pos.mp (show 0<((T.erase i).erase j).card by
      rw [card_erase_of_mem hj];omega)
    obtain ⟨ji,jt⟩:=mem_erase.mp hj
    obtain ⟨kj,kl⟩:=mem_erase.mp hk
    obtain ⟨ki,kt⟩:=mem_erase.mp kl
    exact free _ _ _ (full i hi j jt ji.symm) (full i hi k kt ki.symm) (full j jt k kt kj.symm)
  obtain ⟨i,hi,j,hj,ne,off⟩:=miss
  have pick (a) (ha : a∈T) : a≠x ∧ a∈U ∧ ¬R x a := by
    obtain ⟨ne',h⟩ := mem_erase.mp ha
    obtain ⟨ha',hn⟩:= mem_sdiff.mp h
    exact ⟨ne',ha',fun r => hn (mem_filter.mpr ⟨ha',r⟩)⟩
  obtain ⟨ix,iu,xi⟩:=pick i hi
  obtain ⟨jx,ju,xj⟩:=pick j hj
  refine ⟨{x,i,j},by simp [insert_subset_iff,hx,iu,ju],?_,?_⟩
  · rw [card_insert_of_notMem (by simp [ix.symm,jx.symm]),card_pair ne]
  · intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      solve | exact irrefl _ | assumption | exact fun h => off (sym _ _ h) |
        exact fun h => xi (sym _ _ h) | exact fun h => xj (sym _ _ h)

/-- After deleting an independent triple just two vertices remain.
If they are adjacent, each of the three is adjacent to at most one of them. -/
theorem paintFive (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (free : ∀ i j k,R i j → R i k → ¬R j k)
    (Y S : Finset I) (yc : Y.card=5) (sub : S⊆Y) (sc : S.card=3)
    (ind : ∀ i∈S,∀ j∈S,¬R i j) :
    ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j := by
  classical
  have parts (X : Finset I) (left : ∀ i∈X,∀ j∈X,¬R i j)
      (right : ∀ i∈Y\X,∀ j∈Y\X,¬R i j) :
      ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j := by
    refine ⟨fun i => if i∈X then 0 else 1,?_⟩
    intro i hi j hj r
    by_cases a : i∈X <;> by_cases b : j∈X
    · exact (left _ a _ b r).elim
    · simp [a,b]
    · simp [a,b]
    · exact (right _ (mem_sdiff.mpr ⟨hi,a⟩) _ (mem_sdiff.mpr ⟨hj,b⟩) r).elim
  by_cases ok : ∀ i∈Y\S,∀ j∈Y\S,¬R i j
  · exact parts S ind ok
  push Not at ok
  obtain ⟨x,hx,y,hy,r⟩:=ok
  have ne : x≠y := fun h => by subst y;exact free _ _ _ r r r
  have eq : ({x,y}:Finset I)=Y\S := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hx,hy]) (by rw [card_pair ne,card_sdiff_of_subset sub,yc,sc])
  let X := Y.filter (fun i => ¬R x i)
  have keep (i : I) (hi : i∈X) : i=x ∨ i∈S := by
    obtain ⟨iy,off⟩:=mem_filter.mp hi
    by_cases is : i∈S
    · exact Or.inr is
    have m : i∈Y\S := mem_sdiff.mpr ⟨iy,is⟩
    rw [←eq,mem_insert,mem_singleton] at m
    exact Or.inl (m.resolve_right (by intro h;apply off;rw [h];exact r))
  have out (i : I) (hi : i∈Y\X) : R x i := by
    obtain ⟨iy,no⟩:=mem_sdiff.mp hi
    by_contra bad
    exact no (mem_filter.mpr ⟨iy,bad⟩)
  apply parts X _ (fun i hi j hj => free x i j (out i hi) (out j hj))
  intro i hi j hj adj
  rcases keep i hi with rfl|a
  · exact (mem_filter.mp hj).2 adj
  rcases keep j hj with rfl|b
  · exact (mem_filter.mp hi).2 (sym _ _ adj)
  exact ind _ a _ b adj
#print axioms independentTriple
#print axioms paintFive
end LongReturns.Window55
