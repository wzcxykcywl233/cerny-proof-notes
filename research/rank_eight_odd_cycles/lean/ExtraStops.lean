import OddLate
import OrbitCases
import CoreLift

/-! Sharpen the odd-cycle bills by reusing a three-hole turn on the
closed branch, or the cheap disjoint-edge estimate otherwise. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive LowWord.Reuse Window54
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def adjustment (n r K L A W J : ℕ) :=
  (A=2*L ∧ W=min (K+4*L) (toll K L) ∧ J=n-(r-6)) ∨
  (A=K+L ∧ W=toll K L ∧ J=min (n-(r-6)) (4*L))

set_option maxHeartbeats 1400000 in
theorem extraStops (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (r : ℕ) (lo : 9≤r) (ge : r≤Fintype.card Q)
    (a : α) (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (perm : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (hi : v.length≤Fintype.card Q-r+1) (late : (Fintype.card Q-r)/2+1<v.length) :
    ∃ (K L A W J : ℕ) (x y z : List α),
      2*K+L≤Fintype.card Q-r+6 ∧ v.length+L≤Fintype.card Q-r+3 ∧
      adjustment (Fintype.card Q) r K L A W J ∧
      (univ.image (fun q => M.evalFrom q [a])).card≤r ∧
      x.length≤v.length+2 ∧ (univ.image (fun q => M.evalFrom q x)).card≤r-1 ∧
      y.length≤2*v.length+3+A ∧ (univ.image (fun q => M.evalFrom q y)).card≤r-2 ∧
      z.length≤3*v.length+4+A+W ∧ (univ.image (fun q => M.evalFrom q z)).card≤r-3 ∧
      PairIn M (r-3) (W+(v.length+1)+1+(Fintype.card Q-(r-5))) ∧
      PairIn M (r-4) (W+(v.length+1)+J+1+(Fintype.card Q-(r-7))) ∧
      Turn M e (r-1) (A+(v.length+1)) ∧
      Turn M e (r-2) (W+(v.length+1)) := by
  obtain ⟨l,k,lk,small,tr,two,phys,window⟩ := jointMenu M reach e c v bad perm
    (by rw [Fintype.card_fin];exact hi) (by rw [Fintype.card_fin];exact late)
  simp only [Fintype.card_fin] at phys window
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (perm [] (by simp;omega)) i
    exact ⟨e j,hj⟩
  have good (u : List α) (h : u.length≤k) := perm u (h.trans_lt small)
  let X := univ.image (ret M e c v)
  have low : X.card≤r-1 := by
    have up := X.card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin r)).card := by
      change X.card=_
      rw [card_univ,Fintype.card_fin]
      rw [Fintype.card_fin] at up
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  have gate (i : Fin r) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  let x := a::(v++[a])
  have lands (q : Q) : ∃ i∈X,M.evalFrom q x=e i :=
    ⟨_,mem_image_of_mem _ (mem_univ (c q)),by unfold x;rw [DFA.evalFrom_cons,entry,gate]⟩
  have choose : ∃ A W J : ℕ,adjustment (Fintype.card Q) r (k+1) (l+1) A W J ∧
      Turn M e (r-1) (A+(v.length+1)) ∧ Turn M e (r-2) (W+(v.length+1)) ∧
      (J=Fintype.card Q-(r-6) ∨ Turn M e (r-3) (W+(v.length+1)+J)):=by
    rcases alternatives M a e c entry (by simp;omega) l k lk good tr two v bad with free|held
    · simp only [Fintype.card_fin] at free
      exact ⟨_,_,_,Or.inl ⟨rfl,rfl,rfl⟩,free.1,free.2,Or.inl rfl⟩
    obtain ⟨i,q,U,ne,hit,pos,sub,st,only⟩:=held
    obtain ⟨one,sec⟩:=turns M a e c entry (by simp;omega) l k lk good tr two v bad
    simp only [Fintype.card_fin] at one sec
    have th:=SplitWindow.coreLift M a r (by omega) e c entry l (fun w h => good _ (h.trans lk))
      U pos st only _ sec _ (by simp) _ gate i q ne hit sub
    refine ⟨_,_,_,Or.inr ⟨rfl,rfl,rfl⟩,one,sec,?_⟩
    by_cases h : Fintype.card Q-(r-6)≤4*(l+1)
    · exact Or.inl (min_eq_left h)
    · rw [min_eq_right (by omega)]
      exact Or.inr th
  obtain ⟨A,W,J,which,first,second,last⟩:=choose
  have p : PairIn M (r-3) (W+(v.length+1)+1+(Fintype.card Q-(r-5))):=by
    have t:=second
    rw [show r-2=r-3+1 by omega] at t
    have p:=LowWord.localPrice M hs [a] (r-3) r (by omega) (by omega) (by omega) e c entry onto _ t
    rw [show min (r-3-1) (2*(r-3)+1-r)=r-5 by omega] at p
    exact p
  have q : PairIn M (r-4) (W+(v.length+1)+J+1+(Fintype.card Q-(r-7))):=by
    rcases last with eq|t
    · have pp:=p
      rw [show r-3=r-4+1 by omega] at pp
      have next:=reuse M hs [a] (r-4) r (r-7) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by
          have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e:=by
            intro q h
            obtain ⟨i,_,rfl⟩:=mem_image.mp h
            exact mem_image.mpr ⟨c i,mem_univ _,(entry i).symm⟩
          exact (card_le_card sub).trans (card_image_le.trans (by simp))) _ pp
      simp only [List.length_singleton] at next
      rw [show W+(v.length+1)+1+(Fintype.card Q-(r-5))=W+(v.length+1)+J by omega] at next
      exact next
    · rw [show r-3=r-4+1 by omega] at t
      have next:=LowWord.localPrice M hs [a] (r-4) r (by omega) (by omega) (by omega) e c entry onto _ t
      rw [show min (r-4-1) (2*(r-4)+1-r)=r-7 by omega] at next
      exact next
  obtain ⟨y,Y,yl,lowY,landsY⟩ := continueAt M e (r-1) _ (by omega) first x X low lands
  obtain ⟨z,Z,zl,lowZ,landsZ⟩:=continueAt M e (r-2) _ (by omega) second y Y (by omega) landsY
  have project (w : List α) (W : Finset (Fin r))
      (inside : ∀ q,∃ i∈W,M.evalFrom q w=e i) :
      (univ.image (fun q => M.evalFrom q w)).card≤W.card := by
    have sub : univ.image (fun q => M.evalFrom q w) ⊆ W.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,eq⟩ := inside q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans card_image_le
  have xl : x.length=v.length+2 := by simp [x]
  refine ⟨k+1,l+1,A,W,J,x,y,z,by omega,by omega,which,?_,xl.le,(project _ _ lands).trans low,
    by omega,(project _ _ landsY).trans (by omega),by omega,(project _ _ landsZ).trans (by omega),p,q,first,second⟩
  exact (project [a] univ (fun q => ⟨c q,mem_univ _,entry q⟩)).trans (by simp)

#print axioms extraStops
end LongReturns.OrbitWindow
