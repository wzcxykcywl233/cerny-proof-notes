import CoreLift
import Middle
import NearWindow

/-!
# A seven-set price for an invariant part of the collapsing pair

We extend the common-core argument to the boundary with only one
missing point. If the complement itself is hard, count the cross edges
obtained by pulling back along cheap returns. Three layers suffice.
-/
namespace LongReturns.CrossTen
open Finset CommonCore OrbitWindow SaturatedRows WeightedBallGrowth SplitWindow ChromaticFive

theorem avoidProper {γ I : Type*} [Fintype I] [DecidableEq I]
    (A : DFA γ I) (perm : ∀ b,Function.Injective (fun i => A.step i b))
    (U : Finset I) (pos : U.Nonempty) (st : Closed A U)
    (only : ∀ T : Finset I,T.Nonempty → T≠univ → Closed A T → T=U ∨ T=Uᶜ)
    (D X : Finset I) (sub : D⊆Uᶜ) (start : D.Nonempty) (room : ¬ Uᶜ ⊆ X)
    (m : ℕ) (diff : X.card<D.card+m) :
    ∃ w : List γ,w.length≤ m ∧ ¬ D⊆X.image (fun i => A.evalFrom i w) := by
  classical
  by_contra! all
  let Y (j : ℕ) := univ.filter (fun i => ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D)
  have mem (j : ℕ) (i : I) : i∈Y j ↔ ∃ w : List γ,w.length≤j ∧ A.evalFrom i w∈D := by
    simp [Y]
  have inside (j : ℕ) : D⊆Y j := fun i hi => (mem _ _).mpr ⟨[],by simp,hi⟩
  have cover (j : ℕ) (hj : j≤ m) : Y j⊆X := by
    intro i hi
    obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all w (wl.trans hj) hit)
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A perm w
    change A.evalFrom x w=A.evalFrom i w at eq
    rw [hp,hp] at eq
    exact p.injective eq ▸ hx
  have stay (w : List γ) (i : I) (hi : i∈U) : A.evalFrom i w∈U := by
    induction w generalizing i with
    | nil => exact hi
    | cons b w ih => exact ih _ (st _ hi b)
  obtain ⟨u,hu⟩ := pos
  obtain ⟨d,hd⟩ := start
  have step (j : ℕ) (hj : j< m) : Y j⊂Y (j+1) := by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp hi
      exact (mem _ _).mpr ⟨w,by omega,hit⟩
    intro back
    have keep : Closed A (Y j)ᶜ := by
      intro i hi b
      apply mem_compl.mpr
      intro h
      obtain ⟨w,wl,hit⟩ := (mem _ _).mp h
      exact mem_compl.mp hi (back ((mem _ _).mpr ⟨b::w,by simp;omega,hit⟩))
    have yes : u∈(Y j)ᶜ := by
      apply mem_compl.mpr
      intro contra
      obtain ⟨w,_,hit⟩ := (mem _ _).mp contra
      exact mem_compl.mp (sub hit) (stay w u hu)
    have proper : (Y j)ᶜ≠univ := by
      intro eq
      exact mem_compl.mp (show d∈(Y j)ᶜ from eq ▸ mem_univ d) (inside j hd)
    rcases only _ ⟨u,yes⟩ proper keep with eq|eq
    · have eq' : Y j=Uᶜ := by rw [←eq,compl_compl]
      exact room (by rw [←eq'];exact cover j hj.le)
    · rw [eq] at yes
      exact mem_compl.mp yes hu
  have grow (j : ℕ) (hj : j≤ m) : D.card+j≤(Y j).card := by
    induction j with
    | zero => simpa only [Nat.add_zero] using card_le_card (inside 0)
    | succ j ih =>
      have small := ih (by omega)
      have large := card_lt_card (step j (by omega))
      omega
  exact (not_le.mpr diff) ((grow m le_rfl).trans (card_le_card (cover m le_rfl)))


variable {α Q : Type}
theorem riseEight (M : DFA α Q) (a : α) (r : ℕ)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.step q a=e (c q))
    (l : ℕ) (perm : ∀ w : List α,w.length≤l → Function.Injective (ret M e c w))
    (U : Finset (Fin r)) (pos : U.Nonempty) (st : Closed (action M e c l) U)
    (only : ∀ T : Finset (Fin r),T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ)
    (j : ℕ) (more : r<2*j) (size : j+2≤r)
    (B : ℕ) (posB : 0<B) (prev : Turn M e (j+1) B)
    (h : List α) (hl : h.length≤B) (s : Fin r→Fin r) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : Fin r) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y})
    (edge : U.card=2 → ∃ i∈Uᶜ,∃ q∈Uᶜ,i≠q ∧ Cheap M (B-1) (e i) (e q)) :
    Turn M e j (B+(r-j+1)*(l+1)) := by
  classical
  let R (u v : Fin r) := ∃ (t : List α) (g : Fin r→Fin r),t.length≤B ∧
    (∀ i,M.evalFrom (e i) t=e (g i)) ∧ g u=g v
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤j := by
    by_contra! fail
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show j+1≤X.card by omega)
    obtain ⟨w,f,wl,act,i,hi,t,ht,ne,eq⟩ := prev Y sz
    exact ind _ (sub hi) _ (sub ht) ne ⟨w,f,wl,act,eq⟩
  let A := action M e c l
  have inj (b : Letter α l) : Function.Injective (fun i => A.step i b) := perm b.val b.property
  intro X xc
  obtain ⟨w,wl,move⟩ : ∃ w : List (Letter α l),w.length≤r-j+1 ∧
      ¬Independent R (X.image (fun i => A.evalFrom i w)) := by
    by_cases ind : Independent R X
    swap
    · exact ⟨[],by simp,by simpa using ind⟩
    obtain ⟨D,out,ds,common⟩ := outside R x y xy ⟨h,s,hl,gate,hit⟩ j cap X xc ind
    rw [Fintype.card_fin] at ds
    have small := (card_le_card sub).trans (card_pair xy).le
    have room : ¬ Uᶜ ⊆ X := by
      intro wide
      have big:=card_le_card wide
      rw [card_compl,Fintype.card_fin] at big
      obtain ⟨i,hi,q,hq,ne,w,wl,eq⟩:=edge (by omega)
      apply ind _ (wide hi) _ (wide hq) ne
      refine ⟨w++[a],fun u => c (M.evalFrom (e u) w),by simp;omega,?_,congrArg c eq⟩
      intro u;rw [DFA.evalFrom_of_append];exact entry _
    obtain ⟨w,wl,avoid⟩ := avoidProper A inj U pos st only D X
      (fun i hi => mem_compl.mpr (fun ii => mem_compl.mp (out hi) (sub ii)))
      (card_pos.mp (by omega)) room (r-j+1) (by omega)
    refine ⟨w,wl,fun ind => avoid (common _ ?_ ind)⟩
    obtain ⟨p,hp⟩ := GenericHoles.eval_perm A inj w
    simp only [hp,card_image_of_injective _ p.injective,xc]
  have costBound (w : List (Letter α l)) : cost fee w≤w.length*(l+1) := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have cheap : fee b≤l+1 := Nat.add_le_add_right b.property 1
      simp only [cost_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨z,zl,act⟩ := realize M a e c entry l w
  have bound := zl.trans ((costBound w).trans (Nat.mul_le_mul_right (l+1) wl))
  unfold Independent at move
  push Not at move
  obtain ⟨u,hu,v,hv,ne,t,g,tl,ag,eq⟩ := move
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  refine ⟨z++t,fun i => g (A.evalFrom i w),by rw [List.length_append];omega,?_,
    i,hi,q,hq,fun h => ne (h ▸ rfl),eq⟩
  intro i
  rw [DFA.evalFrom_of_append,act,ag]


abbrev J := Fin 10
variable [Fintype Q]

/-- With two labels in U, each endpoint must have an edge to its complement
if that complement has no internal edge at the one-missing price. -/
theorem seeds (M : DFA α Q) (e : J → Q) (B : ℕ) (prev : Turn M e 9 B)
    (U : Finset J) (sz : U.card=2)
    (hard : ∀ i∈Uᶜ,∀ k∈Uᶜ,i≠k → ¬Cheap M B (e i) (e k))
    (p : J) (pu : p∈U) : ∃ i∈Uᶜ,Cheap M B (e p) (e i) := by
  have sz' : (insert p Uᶜ).card=9 := by
    rw [card_insert_of_notMem (by simpa using pu),card_compl,sz]
    decide
  obtain ⟨z,g,zl,eff,i,hi,k,hk,ne,eq⟩:=prev _ sz'
  have edge : Cheap M B (e i) (e k) := ⟨z,zl,by rw [eff,eff,eq]⟩
  rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hk with rfl|hk₁
  · exact (ne rfl).elim
  · exact ⟨_,hk₁,edge⟩
  · exact ⟨_,hi₁,edge.symm⟩
  · exact (hard _ hi₁ _ hk₁ ne edge).elim

/- Count ordered cross edges. If one level stops growing, the complement
of its projection is closed. The two-orbit condition forces all eight
outside vertices to be incident. Otherwise three levels give five edges. -/
set_option maxHeartbeats 1200000 in
theorem crossFive (M : DFA α Q) (a : α) (e : J → Q) (c : Q → J)
    (entry : ∀ q,M.step q a=e (c q)) (j : ℕ)
    (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (U : Finset J) (sz : U.card=2) (st : Closed (action M e c j) U)
    (only : ∀ T : Finset J,T.Nonempty → T≠univ → Closed (action M e c j) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (seed : ∀ p∈U,∃ i∈Uᶜ,Cheap M B (e p) (e i)) :
    ∃ p∈U,∃ T : Finset J,T⊆Uᶜ ∧ 3≤T.card ∧ ∀ i∈T,Cheap M (B+3*(j+1)) (e p) (e i) := by
  classical
  let A:=action M e c j
  let G (d : ℕ) := (U ×ˢ Uᶜ).filter (fun z => Cheap M (B+d*(j+1)) (e z.1) (e z.2))
  have mem (d : ℕ) (i t : J) : (i,t)∈G d ↔
      (i∈U ∧ t∈Uᶜ) ∧ Cheap M (B+d*(j+1)) (e i) (e t) := by simp only [G,mem_filter,mem_product]
  have pos : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=pos
  have proj : U ⊆ (G 0).image Prod.fst := by
    intro p hp
    obtain ⟨i,hi,h⟩:=seed p hp
    exact mem_image.mpr ⟨(p,i),(mem _ _ _).mpr ⟨⟨hp,hi⟩,by simpa using h⟩,rfl⟩
  have first : 2≤(G 0).card := by
    have := (card_le_card proj).trans card_image_le
    omega
  have step (d : ℕ) (low : (G d).card<5) : (G d).card < (G (d+1)).card := by
    have sub : G d ⊆ G (d+1) := by
      rintro ⟨i,t⟩ h
      obtain ⟨m,h⟩:=(mem _ _ _).mp h
      exact (mem _ _ _).mpr ⟨m,inc h (by rw [Nat.add_mul];omega)⟩
    by_contra! le
    have back := eq_of_subset_of_card_le sub le
    let Y:=(G d).image Prod.snd
    have ys : Y⊆Uᶜ := by
      rintro t ht
      obtain ⟨⟨i,z⟩,iz,rfl⟩:=mem_image.mp ht
      exact ((mem _ _ _).mp iz).1.2
    have closed : Closed A Yᶜ := by
      intro t ht b
      apply mem_compl.mpr
      intro hy
      obtain ⟨⟨p,z⟩,hz,ez⟩:=mem_image.mp hy
      change z=A.step t b at ez
      subst z
      obtain ⟨⟨hp,out⟩,w,wl,hw⟩:=(mem _ _ _).mp hz
      have tu : t∈Uᶜ := mem_compl.mpr (fun h => mem_compl.mp out (st t h b))
      have stepU : U.image (fun r => A.step r b) = U := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun r hr=>st r hr b))
        have inj : Function.Injective (fun i => A.step i b) := perm b.val b.property
        exact (card_image_of_injective U inj).ge
      obtain ⟨i,hi,ip⟩:=mem_image.mp (show p∈U.image (fun r => A.step r b) by rw [stepU];exact hp)
      have act (q : J) : M.evalFrom (e q) (b.val++[a])=e (A.step q b) := by
        rw [DFA.evalFrom_of_append]; exact entry _
      apply mem_compl.mp ht
      refine mem_image.mpr ⟨(i,t),?_,rfl⟩
      rw [back]
      refine (mem _ _ _).mpr ⟨⟨hi,tu⟩,(b.val++[a])++w,?_,?_⟩
      · simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
        have := b.property
        omega
      · rw [DFA.evalFrom_of_append,act,ip,DFA.evalFrom_of_append,act];exact hw
    obtain ⟨i,hi,ip⟩:=seed x hx
    have iy : i∈Y := mem_image.mpr ⟨(x,i),(mem _ _ _).mpr ⟨⟨hx,hi⟩,inc ip (by omega)⟩,rfl⟩
    have xy : x∈Yᶜ:=mem_compl.mpr (fun h => mem_compl.mp (ys h) hx)
    have yprop : Yᶜ≠univ := by intro eq;exact mem_compl.mp (show i∈Yᶜ from eq ▸ mem_univ _) iy
    rcases only _ ⟨x,xy⟩ yprop closed with eq|eq
    · have b : Y.card≤(G d).card:=card_image_le
      have large : Y.card=8:=by rw [←compl_compl Y,eq,card_compl,sz];decide
      omega
    · rw [eq] at xy;exact mem_compl.mp xy hx
  have count (d : ℕ) (h : d≤3) : d+2≤(G d).card := by
    induction d with
    | zero => exact first
    | succ d ih =>
      have h₁:=ih (by omega)
      have h₂:=step d
      by_cases small : (G d).card<5
      · have := h₂ small; omega
      have keep : G d ⊆ G (d+1) := by
        rintro ⟨i,t⟩ h
        obtain ⟨m,h⟩:=(mem _ _ _).mp h
        exact (mem _ _ _).mpr ⟨m,inc h (by rw [Nat.add_mul];omega)⟩
      have := card_le_card keep
      omega
  let T (p : J):=Uᶜ.filter (fun i=>Cheap M (B+3*(j+1)) (e p) (e i))
  by_contra! no
  have small (p : J) (hp : p∈U) : (T p).card≤2 := by
    by_contra! fail
    obtain ⟨i,hi,bad⟩:=no p hp (T p) (filter_subset _ _) (by omega)
    exact bad (mem_filter.mp hi).2
  have sub : G 3 ⊆ U.biUnion (fun p => (T p).image (fun i => (p,i))) := by
    rintro ⟨p,i⟩ h
    obtain ⟨⟨hp,hi⟩,edge⟩:=(mem _ _ _).mp h
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,edge⟩,rfl⟩⟩
  have total : (G 3).card≤4 := calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p ∈ U, 2 := sum_le_sum (fun p hp => card_image_le.trans (small p hp))
    _ = 4 := by simp [sz]
  have := count 3 le_rfl
  omega



/-- A label with four cheap neighbours must be absent from any
seven-set whose pairs are all expensive. -/
theorem anchorPrice (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (B : ℕ) (p : J) (T : Finset J) (sz : 4≤T.card) (out : p∉T)
    (edges : ∀ i∈T,Cheap M B (e p) (e i)) : PairIn M 7 (B+Fintype.card Q) := by
  classical
  intro z _
  obtain ⟨q,hq⟩:=onto p
  let test (y : Q) : ℚ := if c y=p then 1 else 0
  obtain ⟨w,wl,bad⟩:=breakAt 7 (by decide) M hs test z reach q (by simp [test,hq])
  let g (i : Fin 7):= c (M.evalFrom (z i) w)
  have pos : 0<Fintype.card Q:=Fintype.card_pos_iff.mpr ⟨q⟩
  by_contra fail
  have hard (i k : Fin 7) (ne : i≠k) : ¬Cheap M B (e (g i)) (e (g k)) := by
    rintro ⟨v,vl,eff⟩
    apply fail
    exact ⟨i,k,ne,w++a::v,by simp;omega,
      by simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,entry,g] using eff⟩
  have inj : Function.Injective g:=by
    intro i k eq
    by_contra ne
    exact hard i k ne (by rw [eq];exact Cheap.refl _ _ _)
  have avoid (i : Fin 7) : g i≠p := by
    intro eq
    have sub : univ.image g ⊆ Tᶜ:=by
      intro y hy
      obtain ⟨k,_,rfl⟩:=mem_image.mp hy
      apply mem_compl.mpr
      intro hit
      have ne : i≠k:=by intro h;subst k;rw [eq] at hit;exact out hit
      exact hard i k ne (by rw [eq];exact edges _ hit)
    have b:=card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,card_compl,Fintype.card_fin] at b
    change 7≤10-T.card at b
    omega
  apply bad
  exact sum_eq_zero (fun i _ => if_neg (avoid i))

set_option maxHeartbeats 1600000 in
theorem priceSeven (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J→Q) (c : Q→J) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (j : ℕ)
    (perm : ∀ w : List α,w.length≤j → Function.Injective (ret M e c w))
    (U : Finset J) (pos : U.Nonempty) (st : Closed (action M e c j) U)
    (only : ∀ T : Finset J,T.Nonempty → T≠univ → Closed (action M e c j) T → T=U ∨ T=Uᶜ)
    (B : ℕ) (prev : Turn M e 9 B)
    (h : List α) (hl : h.length≤B) (s : J→J) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (x y : J) (xy : x≠y) (hit : s x=s y) (sub : U⊆{x,y}) :
    PairIn M 7 (B+3*(j+1)+Fintype.card Q) := by
  classical
  by_cases easy : U.card=2 → ∃ i∈Uᶜ,∃ q∈Uᶜ,i≠q ∧ Cheap M B (e i) (e q)
  · have step:=riseEight M a 10 e c entry j perm U pos st only 8 (by decide) (by decide)
      (B+1) (by omega) (NearWindow.loosen prev (by omega)) h (by omega) s gate x y xy hit sub
      (by simpa using easy)
    have price:=LowWord.localPrice M hs [a] 7 10 (by decide) (by decide) (by decide) e c entry onto _ step
    have size : 10≤Fintype.card Q:=by simpa [J] using Fintype.card_le_of_surjective c onto
    apply SplitWindow.relax price
    simp only [List.length_singleton]
    omega
  push Not at easy
  obtain ⟨sz,hard⟩:=easy
  obtain ⟨p,hp,T,ts,tc,hT⟩:=crossFive M a e c entry j perm U sz st only B (seeds M e B prev U sz hard)
  have uf : U=({x,y}:Finset J):=eq_of_subset_of_card_le sub (by rw [sz,card_pair xy])
  have other : ∃ q∈U,q≠p ∧ s p=s q:=by
    rw [uf] at hp ⊢
    rcases mem_insert.mp hp with rfl|hy
    · exact ⟨y,by simp,Ne.symm xy,hit⟩
    · obtain rfl:=mem_singleton.mp hy
      exact ⟨x,by simp,xy,hit.symm⟩
  obtain ⟨q,hq,ne,eq⟩:=other
  have out (i : J) (hi : i∈U) : i∉T:=fun ti=>mem_compl.mp (ts ti) hi
  apply anchorPrice M hs reach a e c onto entry _ p (insert q T)
  · rw [card_insert_of_notMem (out q hq)];omega
  · simp [Ne.symm ne,out p hp]
  intro i hi
  rcases mem_insert.mp hi with rfl|hT'
  · exact ⟨h,by omega,by rw [gate,gate,eq]⟩
  · exact hT _ hT'

#print axioms priceSeven


#print axioms crossFive
#print axioms riseEight
end LongReturns.CrossTen
