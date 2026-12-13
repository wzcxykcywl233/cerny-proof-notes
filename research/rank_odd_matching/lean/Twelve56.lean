import Early56
import EightEdges

/-! Twelve short returns suffice for each partition of the eleven labels.
On the three exceptional partitions we only need one complete row and
one complete column between the two orbits meeting the chosen edge. -/
namespace LongReturns.Seven56
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc relax)
open scoped Classical
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem fullRow {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U V : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cv : Cell M e c l V) (cop : Nat.Coprime U.card V.card)
    (size : U.card*(V.card-1)≤12) (cost : R+12*(l+1)≤T)
    {x y : I} (hx : x∈U) (hy : y∈V) (h : Blocked M e T x y) :
    ∃ i∈U,∀ j∈V,Blocked M e R i j := by
  let D:=action M e c l
  let A : DFA (Letter α l) (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(x,y),Set.univ⟩
  let E:=(U ×ˢ V).filter fun z => Blocked M e R z.1 z.2
  have act (w : List (Letter α l)) :
      A.evalFrom (x,y) w=(D.evalFrom x w,D.evalFrom y w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,DFA.evalFrom_of_append,ih]
      rfl
  by_contra! few
  have missing : ¬(U ×ˢ V)⊆E := by
    intro sub
    obtain ⟨i,iu⟩:=cu.1
    obtain ⟨j,jv,no⟩:=few i iu
    exact no (mem_filter.mp (sub (show (i,j)∈U ×ˢ V from mem_product.mpr ⟨iu,jv⟩))).2
  have cap : E.card≤12 := by
    unfold E
    rw [sumRows]
    have ub (i : I) (iu : i∈U) : (V.filter (Blocked M e R i)).card≤V.card-1 := by
      obtain ⟨j,jv,no⟩:=few i iu
      have lt:=card_lt_card (show V.filter (Blocked M e R i) ⊂ V from
        ⟨filter_subset _ _,fun back => no (mem_filter.mp (back jv)).2⟩)
      omega
    exact (sum_le_sum ub).trans (by rw [sum_const,smul_eq_mul];exact size)
  obtain ⟨⟨i,j⟩,ij,off⟩:=not_subset.mp missing
  obtain ⟨iu,jv⟩:=mem_product.mp ij
  obtain ⟨v,_,vx,vy⟩:=productOrbit D U V cop (fun g => perm g.val g.property)
    (cellStep cu) (cellStep cv) cu.2.2.2 cv.2.2.2 x hx y hy i iu j jv
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit A (x,y) E ⟨v,by rw [act,vx,vy];exact off⟩
  rw [act] at out
  exact out (mem_filter.mpr ⟨mem_product.mpr ⟨cellWord cu x hx w,cellWord cv y hy w⟩,
    pushHard entry cost (show w.length≤12 by omega) h⟩)

omit [Fintype Q] [DecidableEq Q] in
private theorem rowCliques {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    (A B C : Finset I) (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C)
    (ab : ∃ x∈A, ∀ j∈B, Blocked M e R x j)
    (ba : ∃ y∈B, ∀ i∈A, Blocked M e R y i)
    (ca : ∀ z∈C, ∃ i∈A, Blocked M e R z i) :
    Clique M e R A ∧ ∀ i∉A, ∀ j∉A, Cheap M R (e i) (e j) := by
  obtain ⟨x,hx,u⟩:=ab
  obtain ⟨y,_,v⟩:=ba
  have near (i : I) (hi : i∉A) : ∃ j∈A, Blocked M e R i j := by
    rcases cover i with h|h|h
    · exact (hi h).elim
    · exact ⟨x,hx,(u i h).rev⟩
    · exact ca i h
  refine ⟨fun i hi j hj => twoWalk paint (v i hi).rev (v j hj),?_⟩
  intro i hi j hj
  obtain ⟨p,hp,r⟩:=near i hi
  obtain ⟨q,hq,s⟩:=near j hj
  exact fourWalk paint r (v p hp).rev (v q hq) s.rev

private abbrev Fits12 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤14) ∨ (a=c ∧ Nat.Coprime a b ∧ a*(b-1)≤12 ∧ b*(a-1)≤12 ∧ a≤11)

set_option maxHeartbeats 1500000 in
private theorem small12 (x y z : ℕ) (xp : 0<x) (yp : 0<y) (zp : 0<z) (total : x+y+z=11) :
    Fits12 x y z ∨ Fits12 x z y ∨ Fits12 y z x ∨ Fits12 y x z := by
  have t : ∀ i j : Fin 11, let a:=i.val;let b:=j.val;let c:=11-a-b
          0<a → 0<b → 0<c →
          Fits12 a b c ∨ Fits12 a c b ∨ Fits12 b c a ∨ Fits12 b a c := by decide
  have h:=t ⟨x,by omega⟩ ⟨y,by omega⟩
  dsimp only at h
  rw [show 11-x-y=z by omega] at h
  exact h xp yp zp

omit [Fintype Q] [DecidableEq Q] in
private theorem threeCells12OfPartition (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (X Y : Finset (Fin 11)) (sub : X⊂Y)
    (cells : ∀ U : Finset (Fin 11), U=X ∨ U=Y\X ∨ U=Yᶜ → Cell M e c l U) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits12 A.card B.card C.card := by
  have a:=cells X (Or.inl rfl)
  have b:=cells (Y\X) (Or.inr (Or.inl rfl))
  have d:=cells Yᶜ (Or.inr (Or.inr rfl))
  have all (i : Fin 11) : i∈X ∨ i∈Y\X ∨ i∈Yᶜ := by
    simp only [mem_sdiff,mem_compl]
    tauto
  have total : X.card+(Y\X).card+Yᶜ.card=11 := by
    rw [card_sdiff_of_subset sub.le,card_compl,Fintype.card_fin]
    have t:=card_le_card sub.le
    have u:=Y.card_le_univ
    rw [Fintype.card_fin] at u
    omega
  rcases small12 _ _ _ (card_pos.mpr a.1) (card_pos.mpr b.1) (card_pos.mpr d.1) total with h|h|h|h
  · exact ⟨X,Y\X,Yᶜ,a,b,d,all,h⟩
  · exact ⟨X,Yᶜ,Y\X,a,d,b,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,Yᶜ,X,b,d,a,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,X,Yᶜ,b,a,d,fun i => by have := all i;tauto,h⟩

private theorem threeCells12 (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits12 A.card B.card C.card := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk (by simpa using size) perm X Y xn xy yp xi yi
  exact threeCells12OfPartition M e c l X Y xy tight

set_option maxHeartbeats 1200000 in
private theorem triPrice12 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (bound : A.card*B.card+C.card≤14) (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') :
    PairIn M 2 (P+Q'+12*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let S:=R+(A.card*B.card-1)*(l+1)
  let T:=R+12*(l+1)
  have cp:=card_pos.mpr cc.1
  have dp:=Nat.mul_pos (card_pos.mpr ca.1) (card_pos.mpr cb.1)
  have st : S+(C.card-1)*(l+1)≤T := by
    unfold S T
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have rs : R≤S:=Nat.le_add_right _ _
  have rt : R≤T:=by omega
  have tt : S≤T:=by omega
  have ct : R+(C.card-1)*(l+1)≤T:=(Nat.add_le_add_right rs _).trans st
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  by_cases hit : ∃ x∈A,∃ y∈B,Blocked M e T x y
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) : Blocked M e R i j := by
      obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
      have p:=pushHard entry (show R+(A.card*B.card-1)*(l+1)≤T from tt) wl ed
      rw [wx,wy] at p
      exact p
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint A B C cb.1 cover all ca' ca.1
      exact fail (relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=directCliques paint B A C ca.1 (fun i => by have := cover i;tauto)
        (fun j hj i hi => (all i hi j hj).rev) cb' cb.1
      exact fail (relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h
  have low (x : I) (hx : x∈A) (y : I) (hy : y∈B) : Cheap M T (e x) (e y) := by
    by_contra no
    exact hit ⟨x,hx,y,hy,no⟩
  have ca' : ∀ z∈C,∃ i∈A,Blocked M e S z i := by
    obtain ⟨x,hx,z,hz,h⟩:=cross A ca.1 ca.2.1
    rcases cover z with az|bz|cz
    · exact (hz az).elim
    · exact (h (low _ hx _ bz)).elim
    · exact spread entry cc ca st cz hx h.rev
  have cb' : ∀ z∈C,∃ j∈B,Blocked M e S z j := by
    obtain ⟨y,hy,z,hz,h⟩:=cross B cb.1 cb.2.1
    rcases cover z with az|bz|cz
    · exact (h (low _ az _ hy).symm).elim
    · exact (hz bz).elim
    · exact spread entry cc cb st cz hy h.rev
  obtain ⟨z,hz⟩:=cc.1
  obtain ⟨x,hx,zx⟩:=ca' z hz
  obtain ⟨y,hy,zy⟩:=cb' z hz
  have all (i : I) (hi : i∈A) (j : I) (hj : j∈B) :
      ∃ u, Blocked M e R i u ∧ Blocked M e R u j := by
    obtain ⟨w,wl,wx,wy⟩:=move x hx y hy i hi j hj
    have fee : R+(A.card*B.card-1)*(l+1)≤S:=le_rfl
    have p:=pushHard entry fee wl zx.rev
    have q:=pushHard entry fee wl zy
    rw [wx] at p
    rw [wy] at q
    exact ⟨_,p,q⟩
  obtain ⟨left,right⟩:=indirectCliques rt paint A B C ca.1 cb.1 cover all
    (fun i hi => by obtain ⟨j,hj,h⟩:=ca' i hi;exact ⟨j,hj,h.down rs⟩)
    (fun i hi => by obtain ⟨j,hj,h⟩:=cb' i hi;exact ⟨j,hj,h.down rs⟩) low
  exact fail (finishCut M hs reach a e c onto entry T C left right)


set_option maxHeartbeats 1200000 in
private theorem direct12 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (sa : A.card*(B.card-1)≤12) (sb : B.card*(A.card-1)≤12) (sc : C.card≤11)
    (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q')
    (hit : ∃ x∈A,∃ y∈B,Blocked M e (P+Q'+12*(l+1)) x y) :
    PairIn M 2 (P+Q'+12*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let T:=R+12*(l+1)
  have rt : R≤T:=by omega
  have ct : R+(C.card-1)*(l+1)≤T:=Nat.add_le_add_left
    (Nat.mul_le_mul_right (l+1) (by omega : C.card-1≤12)) R
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
  · obtain ⟨x,hx,y,hy,ed⟩:=hit
    have ab:=fullRow entry perm ca cb cop sa (show R+12*(l+1)≤T from le_rfl) hx hy ed
    have ba:=fullRow entry perm cb ca cop.symm sb (show R+12*(l+1)≤T from le_rfl) hy hx ed.rev
    obtain ⟨z,hz,t,ht,zd⟩:=cross C cc.1 cc.2.1
    rcases cover t with h|h|h
    · have ca' := spread entry cc ca ct hz h zd
      obtain ⟨left,right⟩:=rowCliques paint A B C cover ab ba ca'
      exact fail (relax (finishCut M hs reach a e c onto entry R A left right)
        (Nat.add_le_add_right rt _))
    · have cb' := spread entry cc cb ct hz h zd
      obtain ⟨left,right⟩:=rowCliques paint B A C (fun i => by have := cover i;tauto) ba ab cb'
      exact fail (relax (finishCut M hs reach a e c onto entry R B left right)
        (Nat.add_le_add_right rt _))
    · exact ht h

theorem thirdPrice (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α)
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l)
    (multi : ¬Two M e c (v.length-1) (v.length-1))
    (P R : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 R) :
    PairIn M 2 (P+R+12*(l+1)+Fintype.card Q) := by
  have perm (u : List α) (h : u.length≤l) := earlier u (by omega)
  obtain ⟨A,B,C,ca,cb,cc,cover,fit⟩:=threeCells12 M reach e c ei onto l (v.length-1)
    (by omega) small (fun u h => earlier u (by omega)) multi
  rcases fit with ⟨cop,cap⟩|⟨same,cop,sa,sb,sc⟩
  · exact triPrice12 M hs reach a e c onto entry l perm A B C ca cb cc cover cop cap P R p3 p5
  by_contra fail
  have paint:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P R p3 p5)
  obtain ⟨x,hx,y,hy,h⟩:=crossCut M hs reach a e c onto entry (P+R) (P+R+12*(l+1))
    (by omega) paint fail B cb.1 cb.2.1
  rcases cover y with t|t|t
  · exact fail (direct12 M hs reach a e c onto entry l perm A B C ca cb cc cover cop sa sb (by omega)
      P R p3 p5 ⟨y,t,x,hx,h.rev⟩)
  · exact hy t
  · exact fail (direct12 M hs reach a e c onto entry l perm C B A cc cb ca
      (fun i => by have := cover i;tauto) (by rw [←same];exact cop)
      (by rw [←same];exact sa) (by rw [←same];exact sb) sc P R p3 p5 ⟨y,t,x,hx,h.rev⟩)

theorem withThree12 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+301≤34*v.length+73*Fintype.card Q+12*(l+1) := by
  refine compact56 M hs a size reach e c ei onto entry v depth bad earlier _ ?_ (by omega)
  intro _ multi P R p3 p5 _
  exact thirdPrice M hs a reach e c ei onto entry v earlier l lk small multi P R p3 p5

#print axioms thirdPrice
#print axioms fullRow
#print axioms withThree12
end LongReturns.Seven56
