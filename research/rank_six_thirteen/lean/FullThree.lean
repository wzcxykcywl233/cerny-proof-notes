import FourSteps

/-! Price the six-label route with a uniform bound on positive two-hole
avoidance, and price the final two-colour correction using actual two-step
ball growth. Adapted from ColorBall, SixOdd and OddRoute. -/
namespace LongReturns
namespace FourMoves
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth ColorBall

def Escape (A : Set Perm) (p : A → ℕ) (B : ℕ) := ∀ H F : Edge,H.card=2 → F.card=2 →
    ∃ w : List A,cost p w≤B ∧ Disjoint (H.image (fun i => (action A).evalFrom i w)) F

theorem kernel (A : Set Perm) (p : A → ℕ) (B v : ℕ) (esc : Escape A p B)
    (four : Growth (action A) p v 4) (room : v≤B) (K : Edge) (kk : K.card=2) :
    ∃ c : I → Fin 3,Function.Surjective c ∧ ∀ x y,c x=c y → x=y ∨ CheapPair A p B K x y := by
  classical
  have capacity : Kᶜ.card=4 := by rw [card_compl,Fintype.card_fin,kk]
  have notall : Kᶜ≠univ := by intro h;rw [h,card_univ,Fintype.card_fin] at capacity;omega
  have preCard (w : List A) : (pre A K w).card=2 := (size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans kk
  apply ColorBall.cover
  · intro x y e
    obtain ⟨ne,w,wl,edge⟩ := e
    exact ⟨ne.symm,w,wl,by rw [edge,Finset.pair_comm]⟩
  · exact fun _ e => e.1 rfl
  · intro x
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤v ∧ (action A).evalFrom x w∈K := by
      by_contra! all
      have bad := four {x} Kᶜ (by simp) notall (by
        intro z hz w wl
        have zx : z=x := by simpa using hz
        exact zx ▸ mem_compl.mpr (all w wl))
      rw [card_singleton,capacity] at bad
      omega
    have mem := (mem_pre _ _ _ _).mpr hit
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨j,ne,w,wl.trans room,eq⟩
    · exact ⟨i,ne.symm,w,wl.trans room,by rw [eq,Finset.pair_comm]⟩
  · intro T tc
    have cc : Tᶜ.card=2 := by rw [card_compl,Fintype.card_fin,tc]
    obtain ⟨w,wl,avoids⟩ := esc Tᶜ K cc kk
    have enclosed : pre A K w⊆T := by
      intro x hx
      by_contra out
      exact disjoint_left.mp avoids (mem_image_of_mem _ (mem_compl.mpr out)) ((mem_pre _ _ _ _).mp hx)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (preCard w)
    rw [eq] at enclosed
    exact ⟨x,enclosed (by simp),y,enclosed (by simp),ne,w,wl,eq⟩


end FourMoves

namespace SixOdd
open Finset ChromaticFive
variable {α Q : Type*}
private theorem allThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
    Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
  classical
  by_contra! bad
  obtain ⟨xy,xz,yz⟩ := bad
  have xy' : ¬ Cheap M B y x := fun a => xy a.symm
  have xz' : ¬ Cheap M B z x := fun a => xz a.symm
  have yz' : ¬ Cheap M B z y := fun a => yz a.symm
  have nxy : x≠y := fun e => xy (e ▸ Cheap.refl _ _ _)
  have nxz : x≠z := fun e => xz (e ▸ Cheap.refl _ _ _)
  have nyz : y≠z := fun e => yz (e ▸ Cheap.refl _ _ _)
  have nyx := nxy.symm
  have nzx := nxz.symm
  have nzy := nyz.symm
  let s : Fin 3→Q := ![x,y,z]
  have si : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [s]
  obtain ⟨i,j,diff,ed⟩ := h s si
  fin_cases i <;> fin_cases j <;> simp_all [s]



theorem bySpread (M : DFA α Q) (e : I→Q) (C : ℕ)
    (moves : ∀ x : I,∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ Travel M e C x y ∧ Travel M e C x z)
    (B : ℕ) (hit : PairIn M 3 B) :
    ∃ p : I→Fin 2,∀ i j,p i=p j → Cheap M (B+C) (e i) (e j) := by
  classical
  let q (K : ℕ) (i j : I) := Cheap M K (e i) (e j)
  have tri (i j k : I) : q B i j ∨ q B i k ∨ q B j k := allThree M hit _ _ _
  have up {i j : I} (h : q B i j) : q (B+C) i j := by
    obtain ⟨w,wl,eff⟩ := h
    exact ⟨w,by omega,eff⟩
  have tri' (i j r : I) : q (B+C) i j ∨ q (B+C) i r ∨ q (B+C) j r :=
    (tri i j r).imp up (Or.imp up up)
  by_contra fail
  have bad : ¬Good (q (B+C)) 6 := by
    rintro ⟨p,cp⟩
    exact fail ⟨p,fun i j => cp i j (by omega) (by omega)⟩
  obtain ⟨x,bx⟩ := findHole (q (B+C)) (fun i => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri' bad
  obtain ⟨y,z,xy,xz,yz,g,h⟩ := moves x
  have carry (s : I) (tr : Travel M e (C) x s) : ¬Good (q B) s.val := by
    obtain ⟨p,w,wl,px,eff⟩ := tr
    rintro ⟨paint,cp⟩
    apply bx
    refine ⟨paint ∘ p,?_⟩
    intro i j ix jx eq
    have ne (i : I) (ix : i.val≠x.val) : (p i).val≠s.val := fun e =>
      ix (congrArg Fin.val (p.injective ((Fin.ext e).trans px.symm)))
    obtain ⟨v,vl,hit'⟩ := cp _ _ (ne i ix) (ne j jx) eq
    exact ⟨w++v,by simp only [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,eff,eff,hit']⟩
  exact cap (q B) (fun _ => Cheap.refl _ _ _) (fun _ _ => Cheap.symm) tri x y z xy xz yz
    (carry x ⟨1,[],by simp,rfl,fun _ => rfl⟩) (carry y g) (carry z h)
end SixOdd

namespace FourMoves
open ChromaticFive EdgeOrbitSix
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem escapeFour {A : Set Perm} (reach : ∀ i j, ∃ w : List A, (action A).evalFrom i w=j)
    (p : A → ℕ) (K : ℕ) (fp : ∀ b,p b≤K) : Escape A p (4*K) := by
  intro H F h f
  obtain ⟨w,wl,d⟩:=moves reach H F h f
  have costMax (z : List A) : cost p z≤z.length*K:=by
    induction z with
    | nil => simp
    | cons b z ih =>
      simp only [cost_cons,List.length_cons,Nat.succ_mul]
      have :=fp b
      omega
  exact ⟨w,(costMax w).trans (Nat.mul_le_mul_right _ wl),d⟩

theorem weightedSpread {α Q : Type*} (M : DFA α Q) (e : I→Q)
    (A : Set Perm) (p : A→ℕ) (C : ℕ) (grow : Growth (action A) p C 2)
    (raw : ∀ w : List A,∃ z : List α,z.length≤cost p w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w)) (x : I) :
    ∃ y z,x≠y ∧ x≠z ∧ y≠z ∧ SixOdd.Travel M e C x y ∧ SixOdd.Travel M e C x z := by
  have leave (U : Edge) (sz : U.card≤2) : ∃ y,y∉U ∧ SixOdd.Travel M e C x y:=by
    have proper : U≠univ:=by intro eq;rw [eq,card_univ,Fintype.card_fin] at sz;omega
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤C ∧ (action A).evalFrom x w∉U:=by
      by_contra! all
      have b:=grow {x} U (by simp) proper (by
        intro i hi v vl
        have ix : i=x:=by simpa using hi
        exact ix ▸ all _ vl)
      rw [card_singleton] at b;omega
    obtain ⟨g,hg⟩:=eval_perm A w
    obtain ⟨u,ul,hu⟩:=raw w
    exact ⟨_,hit,g,u,ul.trans wl,(hg _).symm,fun i => by rw [hu,hg]⟩
  obtain ⟨y,hy,a⟩:=leave {x} (by simp)
  obtain ⟨z,hz,b⟩:=leave {x,y} (card_le_two)
  simp only [mem_insert,mem_singleton,not_or] at hy hz
  exact ⟨y,z,Ne.symm hy,Ne.symm hz.1,Ne.symm hz.2,a,b⟩

set_option maxHeartbeats 1000000 in
theorem route {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q))
    (N : ℕ) (n : Fintype.card Q=N) (ge : 6≤N)
    (l k : ℕ) (lk : l≤k) (chain : NoChain M e c l k)
    (full : ∀ i : I,MulAction.orbit (Subgroup.closure (generator M e c k)) i=Set.univ)
    (v : List α) (bad : ¬Function.Injective (row M e c v))
    (W : ℕ) (hw : (k+1)+3*(l+1)≤W)
    (pass : ∀ p : generator M e c k → ℕ,
      (∀ i j,∃ u : List (generator M e c k),(action _).evalFrom i u=j) →
      (∀ b,p b≤k+1) → (∀ b,b.val∈generator M e c l → p b≤l+1) →
      Escape (generator M e c k) p W) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤5*v.length+4+4*(k+1)+5*(l+1)+2*W+3*N := by
  classical
  let A := generator M e c k
  let cheap (g : A) := g.val∈generator M e c l
  let price (g : A) := if cheap g then l+1 else k+1
  have cp (b : A) (bc : cheap b) : price b≤l+1 := by simp [price,bc]
  have fp (b : A) : price b≤l+1+(k-l) := by by_cases bc : cheap b <;> simp [price,bc];omega
  have move (i j : I) : ∃ w : List A,(action A).evalFrom i w=j := by
    obtain ⟨g,eq⟩ : j∈MulAction.orbit (Subgroup.closure A) i := (full i) ▸ Set.mem_univ _
    obtain ⟨u,act⟩ := positive A g
    exact ⟨u,(act i).trans eq⟩
  have raw (w : List A) : ∃ z : List α,z.length≤cost price w ∧ ∀ i,M.evalFrom (e i) z=e ((action A).evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      have one : ∃ t : List α,t.length+1≤price b ∧ ∀ i,c (M.evalFrom (e i) t)=b.val i := by
        by_cases bc : cheap b
        · obtain ⟨t,tl,act⟩ := bc
          exact ⟨t,by simp [price,show cheap b from ⟨t,tl,act⟩];omega,act⟩
        · obtain ⟨t,tl,act⟩ := b.property
          exact ⟨t,by simp [price,bc];omega,act⟩
      obtain ⟨t,tl,act⟩ := one;obtain ⟨u,ul,act'⟩ := ih
      refine ⟨(t++[a])++u,by simp;omega,?_⟩
      intro i;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.evalFrom (M.step (M.evalFrom (e i) t) a) u=_
      rw [entry,act,act'];rfl
  let s := row M e c v
  let h := v++[a]
  have gate (i : I) : M.evalFrom (e i) h=e (s i) := by simpa [h,s,row,DFA.evalFrom_of_append] using entry (M.evalFrom (e i) v)
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by by_contra! good;exact bad (fun i j eq => by by_contra ne;exact (good i j ne) eq)
  obtain ⟨x,y,ne,hit⟩ := coll
  obtain ⟨u,T,tc,lands,ul⟩ := TwoPriceSixPrefix.to_three M a e c entry l k lk chain full v bad
  have maxprice (g : A) : price g≤k+1 := by have := fp g;omega
  have grow := WeightedBallGrowth.grow (action A) price cheap (l+1) (k+1) (by omega) cp maxprice move chain
  obtain ⟨color,_,tight⟩ := kernel A price W ((k+1)+3*(l+1)) (pass price move maxprice cp)
    (grow 3) hw {x,y} (card_pair ne)
  let B:=W
  have easy (i j : I) (eq : color i=color j) : Cheap M (B+h.length) (e i) (e j) := by
    rcases tight i j eq with rfl|⟨_,w,wl,edge⟩
    · exact Cheap.refl _ _ _
    obtain ⟨r,rl,act⟩ := raw w
    have same (q : I) (hq : q∈({i,j} : Finset I)) : M.evalFrom (e q) (r++h)=e (s y) := by
      have mem := (mem_pre A {x,y} w q).mp (by rw [edge];exact hq)
      rw [DFA.evalFrom_of_append,act,gate]
      rcases mem_insert.mp mem with one|two
      · rw [one,hit]
      · rw [mem_singleton.mp two]
    exact ⟨r++h,by simp only [List.length_append];exact Nat.add_le_add_right (rl.trans wl) _,
      (same i (by simp)).trans (same j (by simp)).symm⟩
  have three := ChromaticFourTail.step M hs (k:=3) (by decide) e [a] c entry color _ easy
  obtain ⟨col,ok⟩ := SixOdd.bySpread M e _ (weightedSpread M e A price _ (grow 1) raw) _ three
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry col _ ok
  have at3 : (univ.image (fun q => M.evalFrom q u)).card≤3 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆T.image e := by
      intro q hq
      obtain ⟨r,_,rfl⟩ := mem_image.mp hq
      obtain ⟨i,hi,eq⟩ := lands r
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans tc)
  obtain ⟨z,zl,hz⟩ := drop M 3 _ three _ at3
  obtain ⟨w,wl,hw⟩ := drop M 2 _ two _ hz
  exact ⟨u++z++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw),by
    simp [B,h,n] at zl wl; simp only [List.length_append];omega⟩




theorem fullThree {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I)
    (entry : ∀ q,M.step q a=e (c q)) (n : Fintype.card Q=13)
    (full : ThirteenOdd.Full M e c 3)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) (vl : v.length≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤141 := by
  obtain ⟨w,hw,wl⟩:=route M hs a e c entry 13 n (by decide) 3 3 le_rfl
    (ThirteenOdd.chainSelf M e c 3 full) full v bad 16 (by decide)
    (fun p move maxP _ => escapeFour move p 4 maxP)
  exact ⟨w,hw,by omega⟩

#print axioms route
#print axioms fullThree
end FourMoves
end LongReturns
