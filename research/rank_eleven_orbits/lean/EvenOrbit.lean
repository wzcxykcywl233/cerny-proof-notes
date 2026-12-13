import BadDeletes
import SplitLabels
import OddSum

/-! Lift a colouring bound by two vertices at cost 2K. It suffices
that every orbit has size at least three. No transitivity or group
inverse is needed, and all costs are measured on the original DFA. -/
namespace LongReturns.TightOdd
open Finset SplitWindow ChromaticFive OddCycle
variable {I γ α Q : Type} [DecidableEq I] [Fintype I]

theorem moveTwice (D : DFA γ I) (inj : ∀ b,Function.Injective (fun i => D.step i b))
    (U : Finset I) (r : ℕ) (lo : 5≤r) (odd : r%2=1) (uc : U.card=r+1)
    (st : Closed D U)
    (room : ∀ W : Finset I,W.Nonempty → W⊆U → W.card≤2 → ¬Closed D W)
    (R T : I→I→Prop) (sym : ∀ i j,R i j → R j i) (sym' : ∀ i j,T i j → T j i)
    (push : ∀ w : List γ,w.length≤2 → ∀ i j,T i j → R (D.evalFrom i w) (D.evalFrom j w))
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V) :
    Bicolour T U := by
  classical
  refine extend T sym' U (r-1) (by omega) (by omega) ?_
  intro V sub bound
  obtain ⟨x,hx,miss⟩ : ∃ x∈U,x∉V := by
    by_contra! no
    have h:=card_le_card (show U⊆V from fun i hi => no i hi)
    omega
  by_contra fail
  have stay (i : I) (hi : i∈U) (w : List γ) : D.evalFrom i w∈U := by
    induction w generalizing i with
    | nil => exact hi
    | cons b w ih => exact ih _ (st _ hi b)
  have bad (w : List γ) (wl : w.length≤2) : ¬Bicolour R (U.erase (D.evalFrom x w)) := by
    rintro ⟨col,ok⟩
    have mono : Function.Injective (fun i => D.evalFrom i w) := by
      clear wl ok
      induction w with
      | nil => exact Function.injective_id
      | cons b w ih => exact ih.comp (inj b)
    have lands (i) (hi : i∈V) : D.evalFrom i w∈U.erase (D.evalFrom x w) :=
      mem_erase.mpr ⟨fun h => miss (mono h ▸ hi),stay _ (sub hi) w⟩
    exact fail ⟨fun i => col (D.evalFrom i w),fun i hi j hj h =>
      ok _ (lands i hi) _ (lands j hj) (push w wl i j h)⟩
  have moved : ∃ b,D.step x b≠x := by
    by_contra! fix
    apply room {x} (by simp) (by simpa using hx) (by simp)
    intro i hi b
    rw [mem_singleton.mp hi,fix,mem_singleton]
  obtain ⟨b,diff⟩:=moved
  let y:=D.step x b
  have hy : y∈U:=st _ hx b
  let F:Finset I:={x,y}
  have fc : F.card=2:=card_pair diff.symm
  have esc : ∃ w : List γ,w.length≤2 ∧ D.evalFrom x w∉F := by
    by_contra! no
    obtain ⟨W,wn,ws,wc⟩:=trapped D F fc x no
    exact room W wn (ws.trans (by simp [F,insert_subset_iff,hx,hy])) ((card_le_card ws).trans fc.le) wc
  obtain ⟨w,wl,out⟩:=esc
  simp only [F,mem_insert,mem_singleton,not_or] at out
  exact notThree R sym U r lo uc small x y _ hx hy (stay x hx w)
    diff.symm (Ne.symm out.1) (Ne.symm out.2) (bad [] (by simp)) (bad [b] (by simp)) (bad w wl)

theorem evenOrbit (M : DFA α Q) (e : I→Q)
    (D : DFA γ I) (inj : ∀ b,Function.Injective (fun i => D.step i b))
    (K : ℕ) (realize : ∀ b,∃ w : List α,w.length≤K ∧ ∀ i,M.evalFrom (e i) w=e (D.step i b))
    (U : Finset I) (h : ℕ) (lo : 3≤h) (uc : U.card=2*h)
    (st : Closed D U)
    (room : ∀ W : Finset I,W.Nonempty → W⊆U → W.card≤2 → ¬Closed D W)
    (B : ℕ) (paint : Paint M e (2*h-2) B) :
    ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,col i=col j → Cheap M (B+2*K) (e i) (e j) := by
  let R (i j : I):= ¬Cheap M B (e i) (e j)
  let T (i j : I):= ¬Cheap M (B+2*K) (e i) (e j)
  have small (V : Finset I) (_ : V⊆U) (sz : V.card<2*h-1) : Bicolour R V := by
    obtain ⟨f,ok⟩:=paint V (by omega)
    exact ⟨f,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  have act (w : List γ) :
      ∃ v : List α,v.length≤w.length*K ∧ ∀ i,M.evalFrom (e i) v=e (D.evalFrom i w) := by
    induction w with
    | nil => exact ⟨[],by simp,fun _ => rfl⟩
    | cons b w ih =>
      obtain ⟨u,ul,hu⟩:=realize b
      obtain ⟨v,vl,hv⟩:=ih
      refine ⟨u++v,by rw [List.length_append,List.length_cons,Nat.add_mul,one_mul];omega,?_⟩
      intro i
      rw [DFA.evalFrom_of_append,hu,hv,DFA.evalFrom_cons]
  have push (w : List γ) (wl : w.length≤2) (i j : I) (t : T i j) :
      R (D.evalFrom i w) (D.evalFrom j w) := by
    obtain ⟨v,vl,hv⟩:=act w
    have le:=vl.trans (Nat.mul_le_mul_right K wl)
    rintro ⟨u,ul,hu⟩
    exact t ⟨v++u,by rw [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,hv,hv,hu]⟩
  obtain ⟨f,ok⟩:=moveTwice D inj U (2*h-1) (by omega) (by omega) (by omega) st room R T
    (fun _ _ r t => r t.symm) (fun _ _ r t => r t.symm) push small
  exact ⟨f,fun i hi j hj eq => by by_contra no;exact ok i hi j hj no eq⟩

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq I] [Fintype I] in
theorem lastEven (M : DFA α Q) (hs : M.IsSynchronizing)
    (h : ℕ) (lo : 3≤h) (u : List α)
    (e : Fin (2*h)→Q) (c : Q→Fin (2*h)) (entry : ∀ q,M.evalFrom q u=e (c q))
    (D : DFA γ (Fin (2*h))) (inj : ∀ b,Function.Injective (fun i => D.step i b))
    (K : ℕ) (realize : ∀ b,∃ w : List α,w.length≤K ∧ ∀ i,M.evalFrom (e i) w=e (D.step i b))
    (room : ∀ W : Finset (Fin (2*h)),W.Nonempty → W.card≤2 → ¬Closed D W)
    (B : ℕ→ℕ) (price : ∀ i,i<h-2 → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B (h-2)+2*K+u.length+Fintype.card Q-1) := by
  have paint := pull M e _ _ (paintOdd M B (h-2) price)
  rw [show 2*(h-2)+2=2*h-2 by omega] at paint
  obtain ⟨col,ok⟩:=evenOrbit M e D inj K realize univ h lo (by simp)
    (fun _ _ _ => mem_univ _) (fun W n _ => room W n) _ paint
  exact pay M hs e c u entry _ (fun _ _ => ⟨col,fun i _ j _ => ok i (mem_univ i) j (mem_univ j)⟩)

#print axioms moveTwice
#print axioms evenOrbit
#print axioms lastEven
end LongReturns.TightOdd
