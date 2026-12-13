import ThreeLeft
import Triple56
import OnlyPair

/-! The three depths at 78 states. Reuse the joint tail for one and
two orbits. A transitive complement of the two fixed points also
suffices. Record necessary conditions in the other case. -/
namespace LongReturns.Seven56
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55
open SplitWindow (relax)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem fewOrbits (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=78)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bot : 17≤v.length) (depth : v.length≤19) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (easy : Two M e c (v.length-1) (v.length-1) ∨
      ∃ (l : ℕ) (x y : Fin 11), l<v.length ∧ x≠y ∧
        ret M e c v x=ret M e c v y ∧
        (∀ u : List α,u.length≤l → ret M e c u x=x) ∧
        Cell M e c l ({x,y} : Finset (Fin 11))ᶜ) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5527 := by
  let h : ℕ:=0
  have le : h≤6:=by omega
  have pos : 1≤v.length:=by omega
  let n:=Fintype.card Q
  let d:=v.length
  let k:=d-1
  have lo : k<v.length:=by omega
  let u10:=a::(v++[a])
  have l10 : u10.length=d+2 := by simp [u10,d]
  have r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10 := by
    let X := univ.image (ret M e c v)
    have low : X.card≤10 := by
      have up := X.card_le_univ
      by_contra! fail
      have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
        change X.card=_
        rw [card_univ,Fintype.card_fin]
        rw [Fintype.card_fin] at up
        omega
      exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
    have sub : univ.image (fun q => M.evalFrom q u10) ⊆ X.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨_,mem_image_of_mem (ret M e c v) (mem_univ (c q)),?_⟩
      rw [show u10=a::(v++[a]) from rfl,DFA.evalFrom_cons,entry,DFA.evalFrom_of_append]
      exact (entry _).symm
    exact (card_le_card sub).trans (card_image_le.trans low)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have p10 : PairIn M 10 (d+n-7-h) := by
    apply SplitWindow.relax (start M hs u10 10 (by decide) (by omega) r10)
    omega
  obtain ⟨u9,l9,r9⟩:=Prices56.advance M 10 _ p10 u10 r10
  have p9 : PairIn M 9 (d+2*n-14-1*h) :=
    relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p10) (by rw [List.length_singleton];omega)
  obtain ⟨u8,l8,r8⟩:=Prices56.advance M 9 _ p9 u9 r9
  have p8 : PairIn M 8 (d+3*n-19-1*h) :=
    relax (reuse M hs [a] 8 11 6 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p9) (by rw [List.length_singleton];omega)
  obtain ⟨u7,l7,r7⟩:=Prices56.advance M 8 _ p8 u8 r8
  have p7 : PairIn M 7 (d+4*n-22-1*h) :=
    relax (reuse M hs [a] 7 11 4 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p8) (by rw [List.length_singleton];omega)
  obtain ⟨u6,l6,r6⟩:=Prices56.advance M 7 _ p7 u7 r7
  have p6 : PairIn M 6 (d+5*n-23-1*h) :=
    relax (reuse M hs [a] 6 11 2 (by decide) (by omega)
      (by decide) (by decide) (by decide) rank _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨u5,l5,r5⟩:=Prices56.advance M 6 _ p6 u6 r6
  have p5 : PairIn M 5 (2*d+6*n-22-1*h) :=
    relax (reuse M hs u10 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) r10 _ p6) (by omega)
  obtain ⟨u4,l4,r4⟩:=Prices56.advance M 5 _ p5 u5 r5
  have p4 : PairIn M 4 (4*d+9*n-28-2*h) :=
    relax (twoWords M hs 4 (by decide) (by omega) u9 [a] r9 rank _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨u3,l3,r3⟩:=Prices56.advance M 4 _ p4 u4 r4
  have p3 : PairIn M 3 (9*d+17*n-66-5*h) :=
    relax (threeExtra M hs 3 (by decide) (by omega) u7 u10 r7 r10 _ p4) (by omega)
  have good (w : List α) (sz : w.length≤k) := earlier w (sz.trans_lt lo)
  have head : u3.length+133+8*h≤12*d+30*n := by
    clear * - size n d h le l10 l9 l8 l7 l6 l5 l4 l3 bot depth
    omega
  have joint : ∃ i j : ℕ,PairIn M 3 i ∧ PairIn M 2 j ∧ u3.length+i+j≤5527 := by
    by_cases tr : Trans M e c k
    · refine ⟨_,_,p3,primeFinal M a e c entry v bad k lo good tr,?_⟩
      clear * - head size n d h le bot depth k
      omega
    by_cases chain : Two M e c k k
    · obtain ⟨i,j,pi,pj,bound⟩:=lastPrices M hs reach a e c ei onto entry k good tr chain
        u10 r10 (by omega) _ _ _ _ _ p3 p5 p4 p7 p9
        (by clear * - size n d h le bot depth k;omega)
        (by clear * - size n d h le bot depth k l10;omega)
      refine ⟨_,_,pi,pj,?_⟩
      clear * - head bound size n d h le bot depth k
      omega
    obtain ⟨l,x,y,lt,ne,eq,fx,cell⟩:=easy.resolve_left chain
    have cheap : Cheap M (9*d+17*n-66-5*h) (e x) (e y) := by
      refine ⟨v++[a],by simp;omega,?_⟩
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
      change M.step _ a=M.step _ a
      rw [entry,entry]
      exact congrArg e eq
    refine ⟨_,_,p3,starPair M hs reach a e c onto entry l x y ne fx cell _ p3 cheap,?_⟩
    clear * - head size n d h le bot depth k l lt
    omega
  obtain ⟨i,j,pi,pj,bound⟩:=joint
  obtain ⟨u2,l2,r2⟩:=Prices56.advance M 3 _ pi u3 r3
  obtain ⟨w,wl,hw⟩:=Prices56.advance M 2 _ pj u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩


#print axioms fewOrbits
end LongReturns.Seven56

namespace LongReturns.Boundary78
open Finset SaturatedRows OrbitWindow ChromaticFive Window55 Seven56
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Thin : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), M.IsSynchronizing →
    ∀ a : α, (univ.image (fun q => M.step q a)).card=11 → Fintype.card Q=78 →
    (∀ x y : Q,∃ w : List α,M.evalFrom x w=y) →
    ∀ (e : Fin 11 → Q) (c : Q → Fin 11), Function.Injective e → Function.Surjective c →
    (∀ q,M.step q a=e (c q)) → ∀ v : List α,17≤v.length → v.length≤19 →
    ¬Function.Injective (ret M e c v) →
    (∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) →
    (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10 →
    let d:=v.length
    let L:=if d=17 then 66 else if d=18 then 64 else 63
    let h:=69-d
    let l:=L-h-1
    ¬PairIn M 10 (L+d+3) →
    (∀ z : List α,(univ.image (fun q => M.evalFrom q z)).card≤9 →
      971<21*d+6*z.length) →
    (∀ (C : ℕ) (z : List α),PairIn M 10 C →
      (univ.image (fun q => M.evalFrom q z)).card≤9 → 1894<8*d+6*z.length+13*C) →
    ¬Two M e c (d-1) (d-1) →
    ∀ x y : Fin 11,x≠y → ret M e c v x=ret M e c v y →
    (∀ t : List α,t.length≤l → ret M e c t x=x ∧ ret M e c t y=y) →
    (∀ t : List α,t.length+h≤L+d →
      Set.InjOn (ret M e c t) ((univ.erase x : Finset (Fin 11)) : Set (Fin 11)) ∧
      Set.InjOn (ret M e c t) ((univ.erase y : Finset (Fin 11)) : Set (Fin 11))) →
    ¬Cell M e c l ({x,y} : Finset (Fin 11))ᶜ →
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5929

set_option maxHeartbeats 3000000 in
theorem narrow (rest : Thin) : FirstThree := by
  intro α Q inst dec M hs a rank size reach e c ei onto entry v lo hi bad earlier small
  let d:=v.length
  let k:=d-1
  let L:=if d=17 then 66 else if d=18 then 64 else 63
  let h:=69-d
  let l:=L-h-1
  have table : (d=17 ∧ L=66) ∨ (d=18 ∧ L=64) ∨ (d=19 ∧ L=63) := by
    unfold L
    split
    · omega
    split <;> omega
  have perm (t : List α) (ht : t.length≤k) := earlier t (by omega)
  have ge : 11≤Fintype.card Q := by omega
  let u:=a::(v++[a])
  have ul : u.length=d+2:=by simp [u,d]
  have rb : (univ.image (fun q => M.evalFrom q [a])).card≤11:=rank.le
  have ru : (univ.image (fun q => M.evalFrom q u)).card≤10:=small
  by_contra slow
  have no : ¬PairIn M 10 (L+d+3) := by
    intro p
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs ge [a] u rb ru _ p
    simp only [List.length_singleton] at wl
    exact slow ⟨w,hw,by omega⟩
  have fail : ¬PairIn M (Fintype.card (Fin 11)-1) (L+v.length+3) := by
    rw [Fintype.card_fin]
    exact no
  have hit : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,eq,ne⟩:=bad
    exact ⟨x,y,ne,eq⟩
  obtain ⟨x,y,ne,eq⟩:=hit
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne eq k l L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have single:=Row56.onlyPair M reach a e c onto entry (by decide) v x y ne eq k h L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have easy:=fewOrbits M hs a size reach e c ei onto entry v lo hi bad earlier
  apply slow
  refine rest M hs a rank size reach e c ei onto entry v lo hi bad earlier small
    no ?_ ?_ ?_ x y ne eq fixed single ?_
  · intro z rz
    obtain ⟨w,hw,wl⟩:=Prices56.threeWords M hs ge [a] u z rb ru rz
    simp only [List.length_singleton] at wl
    by_contra! small
    exact slow ⟨w,hw,by omega⟩
  · intro C z p rz
    obtain ⟨w,hw,wl⟩:=Prices56.threeCosts M hs ge [a] u z rb ru rz C p
    simp only [List.length_singleton] at wl
    by_contra! small
    exact slow ⟨w,hw,by omega⟩
  · intro two
    obtain ⟨w,hw,wl⟩:=easy (.inl two)
    exact slow ⟨w,hw,by omega⟩
  · intro cell
    obtain ⟨w,hw,wl⟩:=easy (.inr ⟨l,x,y,by omega,ne,eq,fun t tl => (fixed t tl).1,cell⟩)
    exact slow ⟨w,hw,by omega⟩

theorem fromThin (rest : Thin) (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤11) (ge : 78≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 :=
  from78 (narrow rest) M hs a rank ge

#print axioms narrow
#print axioms fromThin
end LongReturns.Boundary78
