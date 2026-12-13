import CompactEleven

/-! A fourteen-step budget suffices for three orbits on eleven labels.
In the exceptional partition 3 + 5 + 3 the middle orbit has an edge
to one of the other two, so only the direct product orbit is needed. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private abbrev Fits14 (a b c : ℕ) :=
  (Nat.Coprime a b ∧ a*b+c≤16) ∨ (a=3 ∧ b=5 ∧ c=3)

set_option maxHeartbeats 1500000 in
private theorem small14 (x y z : ℕ) (xp : 0<x) (yp : 0<y) (zp : 0<z) (total : x+y+z=11) :
    Fits14 x y z ∨ Fits14 x z y ∨ Fits14 y z x ∨ Fits14 y x z := by
  have t : ∀ i j : Fin 11, let a:=i.val;let b:=j.val;let c:=11-a-b
          0<a → 0<b → 0<c →
          Fits14 a b c ∨ Fits14 a c b ∨ Fits14 b c a ∨ Fits14 b a c := by decide
  have h:=t ⟨x,by omega⟩ ⟨y,by omega⟩
  dsimp only at h
  rw [show 11-x-y=z by omega] at h
  exact h xp yp zp

omit [Fintype Q] [DecidableEq Q] in
private theorem threeCells14OfPartition (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (X Y : Finset (Fin 11)) (sub : X⊂Y)
    (cells : ∀ U : Finset (Fin 11), U=X ∨ U=Y\X ∨ U=Yᶜ → Cell M e c l U) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits14 A.card B.card C.card := by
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
  rcases small14 _ _ _ (card_pos.mpr a.1) (card_pos.mpr b.1) (card_pos.mpr d.1) total with h|h|h|h
  · exact ⟨X,Y\X,Yᶜ,a,b,d,all,h⟩
  · exact ⟨X,Yᶜ,Y\X,a,d,b,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,Yᶜ,X,b,d,a,fun i => by have := all i;tauto,h⟩
  · exact ⟨Y\X,X,Yᶜ,b,a,d,fun i => by have := all i;tauto,h⟩

private theorem threeCells14 (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k) :
    ∃ A B C : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      (∀ i,i∈A ∨ i∈B ∨ i∈C) ∧ Fits14 A.card B.card C.card := by
  unfold Two at multi
  push Not at multi
  obtain ⟨X,Y,xn,xy,yp,sx,sy,_⟩ := multi
  have xi := OrbitWindow.reflect M e c k k le_rfl perm X sx
  have yi := OrbitWindow.reflect M e c k k le_rfl perm Y sy
  have tight:=threeTight M reach e c ei onto l k lk (by simpa using size) perm X Y xn xy yp xi yi
  exact threeCells14OfPartition M e c l X Y xy tight

set_option maxHeartbeats 1200000 in
private theorem triPrice14 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (cop : Nat.Coprime A.card B.card)
    (bound : A.card*B.card+C.card≤16) (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q') :
    PairIn M 2 (P+Q'+14*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let S:=R+(A.card*B.card-1)*(l+1)
  let T:=R+14*(l+1)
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
private theorem direct14 (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B) (cc : Cell M e c l C)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C) (sa : A.card=3) (sb : B.card=5) (sc : C.card=3)
    (P Q' : ℕ) (p3 : PairIn M 3 P) (p5 : PairIn M 5 Q')
    (hit : ∃ x∈A,∃ y∈B,Blocked M e (P+Q'+14*(l+1)) x y) :
    PairIn M 2 (P+Q'+14*(l+1)+Fintype.card Q) := by
  let R:=P+Q'
  let T:=R+14*(l+1)
  have rt : R≤T:=by omega
  have tt : R+(A.card*B.card-1)*(l+1)≤T := by rw [sa,sb]
  have ct : R+(C.card-1)*(l+1)≤T:=by rw [sc];unfold T;omega
  have cop : Nat.Coprime A.card B.card := by rw [sa,sb];decide
  have paint : OddCycle.Paint M e 6 R:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P Q' p3 p5)
  have move (x : I) (hx : x∈A) (y : I) (hy : y∈B) (i : I) (hi : i∈A) (j : I) (hj : j∈B) :=
    productOrbit (action M e c l) A B cop (fun g => perm g.val g.property)
      (cellStep ca) (cellStep cb) ca.2.2.2 cb.2.2.2 x hx y hy i hi j hj
  by_contra fail
  have cross:=crossCut M hs reach a e c onto entry R T rt paint fail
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

theorem withThree14 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 80≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (l : ℕ) (lk : l<v.length) (small : Fintype.card Q<11+3*(v.length-1)+l) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+375≤35*v.length+80*Fintype.card Q+14*(l+1) := by
  refine compactEleven M hs a size reach e c ei onto entry v depth bad earlier _ ?_ (by omega)
  intro _ multi P R p3 p5 _
  have perm (u : List α) (h : u.length≤l) := earlier u (by omega)
  obtain ⟨A,B,C,ca,cb,cc,cover,fit⟩:=threeCells14 M reach e c ei onto l (v.length-1)
    (by omega) small (fun u h => earlier u (by omega)) multi
  rcases fit with ⟨cop,cap⟩|⟨sa,sb,sc⟩
  · exact triPrice14 M hs reach a e c onto entry l perm A B C ca cb cc cover cop cap P R p3 p5
  by_contra fail
  have paint:=OddCycle.pull M e _ _ (OddCycle.sixPaint M P R p3 p5)
  obtain ⟨x,hx,y,hy,h⟩:=crossCut M hs reach a e c onto entry (P+R) (P+R+14*(l+1))
    (by omega) paint fail B cb.1 cb.2.1
  rcases cover y with t|t|t
  · exact fail (direct14 M hs reach a e c onto entry l perm A B C ca cb cc cover sa sb sc
      P R p3 p5 ⟨y,t,x,hx,h.rev⟩)
  · exact hy t
  · exact fail (direct14 M hs reach a e c onto entry l perm C B A cc cb ca
      (fun i => by have := cover i;tauto) sc sb sa P R p3 p5 ⟨y,t,x,hx,h.rev⟩)

#print axioms withThree14
end LongReturns.Window55
