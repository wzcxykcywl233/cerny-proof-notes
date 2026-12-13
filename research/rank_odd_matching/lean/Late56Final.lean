import ElevenPrime
import TwoWords
import ThreeExtra
import LastPrices

/-! At rank eleven the very first singular word has rank at most ten.
It can be reused to price the triple on the actual seven-point prefix. -/
namespace LongReturns.OrbitWindow
open SplitWindow (relax)
open Finset SaturatedRows ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advance56 (M : DFA α Q) (k B : ℕ) (p : PairIn M k B)
    (v : List α) (rank : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ y : List α,y.length≤v.length+B ∧ (univ.image (fun q => M.evalFrom q y)).card≤k-1 := by
  obtain ⟨w,wl,hw⟩ := drop M k B p _ rank
  refine ⟨v++w,by rw [List.length_append];omega,?_⟩
  simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using hw

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
theorem late56Final (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 11 → Q) (c : Q → Fin 11) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-10) (late : (Fintype.card Q-11)/2+1<v.length)
    (lower : 11≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+352≤80*Fintype.card Q := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  obtain ⟨⟨z,zl,rz⟩,p8⟩ := bounds M hs a 11 (by decide) e c entry onto l k lk good tr two v bad
  have p2 := primeFinal M a e c entry v bad k small good tr
  let X := univ.image (ret M e c v)
  have low : X.card≤11-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 11)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin 11) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  obtain ⟨first,_⟩ := turns M a e c entry (by simp) l k lk good tr two v bad
  rw [Fintype.card_fin] at first
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (11-1) _ (by omega) first x X low lands
  have project (w : List α) (W : Finset (Fin 11))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  have rx : (univ.image (fun q => M.evalFrom q x)).card≤10 := (project _ _ lands).trans low
  have ry : (univ.image (fun q => M.evalFrom q y)).card≤9 := (project _ _ landsY).trans (by omega)
  have r11 : (univ.image (fun q => M.evalFrom q [a])).card≤11 :=
    (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)
  let d := v.length
  let n := Fintype.card Q
  let K := k+1
  let L := l+1
  let T := min (2*K+3*L) (3*K+L)
  unfold toll at p8 zl
  have p10 : PairIn M 10 (d+n-7) :=
    relax (start M hs x 10 (by decide) (by omega) rx) (by omega)
  have p9 : PairIn M 9 (d+2*n-14) :=
    relax (reuse M hs [a] 9 11 8 (by decide) (by omega)
      (by decide) (by decide) (by decide) r11 _ p10) (by rw [List.length_singleton];omega)
  have p8' : PairIn M 8 (d+n+T-4) := relax p8 (by omega)
  obtain ⟨z7,l7,r7⟩ := advance56 M 8 _ p8' z rz
  have p7 : PairIn M 7 (d+2*n+T-7) :=
    relax (reuse M hs [a] 7 11 4 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p8') (by rw [List.length_singleton];omega)
  obtain ⟨z6,l6,r6⟩ := advance56 M 7 _ p7 z7 r7
  have p6 : PairIn M 6 (d+3*n+T-8) :=
    relax (reuse M hs [a] 6 11 2 (by decide) (by omega) (by decide)
      (by decide) (by decide) r11 _ p7) (by rw [List.length_singleton];omega)
  obtain ⟨z5,l5,r5⟩ := advance56 M 6 _ p6 z6 r6
  have p5 : PairIn M 5 (2*d+4*n+T-7) :=
    relax (reuse M hs x 5 10 1 (by decide) (by omega)
      (by decide) (by decide) (by decide) rx _ p6) (by omega)
  obtain ⟨z4,l4,r4⟩ := advance56 M 5 _ p5 z5 r5
  let D := 4*d+K+L+T+6*n-5
  have p4 : PairIn M 4 D :=
    relax (Seven56.twoWords M hs 4 (by decide) (by omega) y [a] ry r11 _ p5)
      (by rw [List.length_singleton];omega)
  obtain ⟨z3,l3,r3⟩ := advance56 M 4 _ p4 z4 r4
  let B := 9*d+2*K+2*L+3*T+9*n-5
  have p3 : PairIn M 3 B :=
    relax (Seven56.threeExtra M hs 3 (by decide) (by omega) z7 x r7 rx _ p4) (by omega)
  have head : z3.length+27≤12*d+2*K+2*L+6*T+16*n := by omega
  have prices : ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧ z3.length+t+s+352≤80*n := by
    by_cases paid : z3.length+B+(50*(k+1)+5*(v.length+1)+1)+352≤80*n
    · exact ⟨_,_,p3,p2,paid⟩
    have goodL (u : List α) (h : u.length≤l) := good u (h.trans lk)
    by_cases connected : Trans M e c l
    · exact ⟨_,_,p3,primeFinal M a e c entry v bad l (by omega) goodL connected,by omega⟩
    have ei : Function.Injective e := fun _ _ h => perm [] (by simp;omega) (congrArg c h)
    have chain : Two M e c l l := by
      intro X Y xn xy yp sx sy
      exact two X Y xn xy yp (fun i hi b h => sx i hi ⟨b.val,h⟩ h)
        (fun i hi b h => sy i hi ⟨b.val,h⟩ h)
    obtain ⟨t,s,h3,h2,ts⟩ := Window55.lastPrices M hs reach a e c ei onto entry
      l goodL connected chain x rx lower _ _ _ _ _ p3 p5 p4 p7 p9 (by omega) (by omega)
    exact ⟨t,s,h3,h2,by omega⟩
  obtain ⟨t,s,h3,h2,ts⟩ := prices
  obtain ⟨z2,l2,r2⟩ := advance56 M 3 _ h3 z3 r3
  obtain ⟨w,wl,hw⟩ := advance56 M 2 _ h2 z2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

#print axioms late56Final
end LongReturns.OrbitWindow
