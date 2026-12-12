import OddWalk
import RankReuse

/-! Pay for only odd-size collisions at the final pair. A projection onto
at most 2m points costs its length, at most n-1 moves to break a colouring,
and one price for each odd size from three to 2m-1. -/
namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
variable {α Q I J : Type}

def Paint (M : DFA α Q) (e : I→Q) (k B : ℕ) :=
  ∀ X : Finset I,X.card≤k → ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,col i=col j → Cheap M B (e i) (e j)

theorem base (M : DFA α Q) (e : I→Q) : Paint M e 2 0 := by
  classical
  intro X h
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le (α:=X) (β:=Fin 2) (by simpa)
  refine ⟨fun i => if hi : i∈X then f ⟨i,hi⟩ else 0,?_⟩
  intro i hi j hj eq
  simp only [dif_pos hi,dif_pos hj] at eq
  have same : i=j := congrArg Subtype.val (f.injective eq)
  rw [same];exact Cheap.refl _ _ _

theorem upgrade [DecidableEq J] (M : DFA α Q) (e : I→Q) (g : J→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M g k B)
    (compress : ∀ Y : Finset I,Y.card≤k+1 →
      ∃ (w : List α) (f : I→J),w.length≤C ∧ (Y.image f).card≤k ∧
        ∀ i∈Y,M.evalFrom (e i) w=g (f i)) :
    Paint M e (k+2) (B+C) := by
  classical
  intro X xc
  let R (i j : I) := ¬Cheap M (B+C) (e i) (e j)
  have sym (i j) (h : R i j) : R j i := fun h' => h h'.symm
  have colors : ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
    apply extend R sym X k ev xc
    intro Y _ yc
    obtain ⟨w,f,wl,small,act⟩:=compress Y yc
    obtain ⟨col,ok⟩:=prev _ small
    refine ⟨col ∘ f,?_⟩
    intro i hi j hj hard eq
    obtain ⟨t,tl,ht⟩:=ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) eq
    exact hard ⟨w++t,by rw [List.length_append];omega,
      by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act i hi,act j hj,ht]⟩
  obtain ⟨col,ok⟩:=colors
  exact ⟨col,fun i hi j hj eq => by by_contra no;exact ok i hi j hj no eq⟩

theorem globalStep [DecidableEq Q] (M : DFA α Q) (k B C : ℕ) (ev : k%2=0)
    (prev : Paint M id k B) (price : PairIn M (k+1) C) :
    Paint M id (k+2) (B+C) := by
  apply upgrade M id id k B C ev prev
  intro Y yc
  obtain ⟨w,wl,ws⟩:=ChromaticFive.drop M _ _ price Y yc
  exact ⟨w,fun i => M.evalFrom i w,wl,ws,fun _ _ => rfl⟩

theorem pull [DecidableEq Q] (M : DFA α Q) (e : I→Q) (k B : ℕ)
    (h : Paint M id k B) : Paint M e k B := by
  intro X xc
  obtain ⟨col,ok⟩:=h (X.image e) (card_image_le.trans xc)
  exact ⟨col ∘ e,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩

theorem turnStep [DecidableEq I] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M e k B) (p : Turn M e (k+1) C) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e e k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],id,by simp,by simpa,fun _ _ => rfl⟩
  obtain ⟨w,f,wl,act,i,hi,j,hj,ne,eq⟩:=p Y (by omega)
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun i _ => act i⟩

theorem localStep [DecidableEq Q] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M id k B)
    (p : ∀ Y : Finset I,Y.card=k+1 → ∃ i∈Y,∃ j∈Y,i≠j ∧ Cheap M C (e i) (e j)) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e id k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],e,by simp,card_image_le.trans small,fun _ _ => rfl⟩
  obtain ⟨i,hi,j,hj,ne,w,wl,eq⟩:=p Y (by omega)
  let f (i : I) := M.evalFrom (e i) w
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun _ _ => rfl⟩

variable [Fintype Q] [DecidableEq Q]

theorem pay (M : DFA α Q) (hs : M.IsSynchronizing) {r : ℕ}
    (e : Fin r→Q) (c : Q→Fin r) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B : ℕ) (p : Paint M e r B) : PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  by_cases size : 2≤Fintype.card Q
  · obtain ⟨col,ok⟩:=p univ (by simp)
    have two:=ChromaticFourTail.step M hs (k:=2) (by decide) e u c entry col B
      (fun i j => ok i (mem_univ i) j (mem_univ j))
    convert two using 1
    omega
  intro f fi
  have h:=Fintype.card_le_of_injective _ fi
  rw [Fintype.card_fin] at h
  omega

omit [Fintype Q] in
theorem fourPaint (M : DFA α Q) (B : ℕ) (t : PairIn M 3 B) :
    Paint M id 4 B := by
  simpa only [Nat.zero_add] using globalStep M 2 0 B (by decide) (base M id) t

omit [Fintype Q] in
theorem sixPaint (M : DFA α Q) (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    Paint M id 6 (B+C) :=
  globalStep M 4 B C (by decide) (fourPaint M B t) p

omit [Fintype Q] in
theorem eightPaint (M : DFA α Q) (B C D : ℕ)
    (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    Paint M id 8 (B+C+D) :=
  globalStep M 6 _ D (by decide) (sixPaint M B C t p) s

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤6)
    (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    PairIn M 2 (B+C+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 6 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (sixPaint M B C t p))

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤8)
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 8 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (eightPaint M B C D t p s))

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (B C D E : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) (r : PairIn M 9 E) :
    PairIn M 2 (B+C+D+E+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 10 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (globalStep M 8 _ E (by decide) (eightPaint M B C D t p s) r))

theorem eightLocal (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C)
    (loc : ∀ X : Finset (Fin 8),X.card=7 → ∃ i∈X,∃ j∈X,i≠j ∧ Cheap M D (e i) (e j)) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _ (localStep M e 6 _ D (by decide) (sixPaint M B C t p) loc)

theorem eightTurns (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : Turn M e 5 C) (s : Turn M e 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _
    (turnStep M e 6 _ D (by decide) (turnStep M e 4 _ C (by decide) (pull M e 4 B (fourPaint M B t)) p) s)

#print axioms upgrade
#print axioms globalStep
#print axioms turnStep
#print axioms six
#print axioms eight
#print axioms ten
#print axioms eightLocal
#print axioms eightTurns
end LongReturns.OddCycle
