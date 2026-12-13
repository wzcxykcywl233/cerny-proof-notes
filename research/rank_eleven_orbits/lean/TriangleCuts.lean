import SplitEleven

/-! A hard edge crosses every proper cut whenever two-colouring on six
labels is known but a fixed price for the last pair is insufficient.
This uses the signed coefficient argument on the smaller side. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Blocked (M : DFA α Q) (e : I→Q) (R : ℕ) (i j : I) := ¬Cheap M R (e i) (e j)

omit [Fintype Q] [DecidableEq Q] in
theorem Blocked.rev {M : DFA α Q} {e : I→Q} {R : ℕ} {i j : I}
    (h : Blocked M e R i j) : Blocked M e R j i := fun q => h q.symm

omit [Fintype Q] [DecidableEq Q] in
theorem Blocked.down {M : DFA α Q} {e : I→Q} {R S : ℕ} {i j : I}
    (h : Blocked M e R i j) (sl : S≤R) : Blocked M e S i j := fun q => h (inc q sl)

omit [Fintype Q] [DecidableEq Q] in
theorem fourWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    {i j k m n : I} (a : Blocked M e R i j) (b : Blocked M e R j k)
    (c : Blocked M e R k m) (d : Blocked M e R m n) : Cheap M R (e i) (e n) := by
  let X : Finset I := {i,j,k,m,n}
  have xc : X.card≤6 := by
    have h₁:=card_insert_le i ({j,k,m,n} : Finset I)
    have h₂:=card_insert_le j ({k,m,n} : Finset I)
    have h₃:=card_insert_le k ({m,n} : Finset I)
    have h₄:=card_insert_le m ({n} : Finset I)
    rw [card_singleton] at h₄
    unfold X;omega
  obtain ⟨col,ok⟩:=paint X xc
  have ab : col i≠col j:=fun eq => a (ok i (by simp [X]) j (by simp [X]) eq)
  have bc : col j≠col k:=fun eq => b (ok j (by simp [X]) k (by simp [X]) eq)
  have cd : col k≠col m:=fun eq => c (ok k (by simp [X]) m (by simp [X]) eq)
  have de : col m≠col n:=fun eq => d (ok m (by simp [X]) n (by simp [X]) eq)
  exact ok i (by simp [X]) n (by simp [X]) (by omega)

omit [Fintype Q] [DecidableEq Q] in
theorem twoWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    {i j k : I} (a : Blocked M e R i j) (b : Blocked M e R j k) :
    Cheap M R (e i) (e k) := fourWalk paint a a.rev a b

omit [DecidableEq Q] in
theorem crossCut (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (R T : ℕ) (rt : R≤T) (paint : OddCycle.Paint M e 6 R)
    (fail : ¬PairIn M 2 (T+Fintype.card Q))
    (A : Finset I) (pos : A.Nonempty) (proper : A≠univ) :
    ∃ x∈A, ∃ y∉A, Blocked M e T x y := by
  have step (U : Finset I) (un : U.Nonempty) (small : U.card≤6)
      (across : ∀ x∈U,∀ y∈Uᶜ,Cheap M T (e x) (e y)) : False := by
    obtain ⟨col,ok⟩:=paint U small
    let X:=U.filter (fun i => col i=0)
    have sub : X⊆U:=filter_subset _ _
    apply fail
    apply pairSign M hs reach a e c onto entry T U un X sub _ _ across
    · intro i hi j hj
      exact inc (ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) rt
    · intro i hi j hj
      obtain ⟨a,b⟩:=mem_sdiff.mp hi
      obtain ⟨c,d⟩:=mem_sdiff.mp hj
      have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
      have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
      exact inc (ok i a j c (by omega)) rt
  by_contra! none
  have all (x : I) (hx : x∈A) (y : I) (hy : y∉A) : Cheap M T (e x) (e y) := by
    by_contra no
    exact none x hx y hy no
  by_cases small : A.card≤6
  · exact step A pos small (fun x hx y hy => all x hx y (mem_compl.mp hy))
  have pos' : Aᶜ.Nonempty := by
    by_contra! h
    apply proper
    simpa using congrArg (fun U : Finset I => Uᶜ) h
  exact step Aᶜ pos' (by rw [card_compl,Fintype.card_fin];omega)
    (fun x hx y hy => (all y (by simpa using hy) x (mem_compl.mp hx)).symm)

omit [DecidableEq Q] in
theorem finishCut (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (T : ℕ)
    (X : Finset I) (x : Clique M e T X)
    (y : ∀ i∉X,∀ j∉X, Cheap M T (e i) (e j)) :
    PairIn M 2 (T+Fintype.card Q) := by
  apply pairSign M hs reach a e c onto entry T univ univ_nonempty X (subset_univ _) x
  · exact fun i hi j hj => y i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2
  · intro i hi j hj
    exact (mem_compl.mp hj (mem_univ _)).elim

omit [Fintype Q] [DecidableEq Q] in
theorem directCliques {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 6 R)
    (A B C : Finset I) (b : B.Nonempty) (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C)
    (ab : ∀ i∈A, ∀ j∈B, Blocked M e R i j)
    (ca : ∀ z∈C, ∃ i∈A, Blocked M e R z i)
    (a : A.Nonempty) :
    Clique M e R A ∧ ∀ i∉A, ∀ j∉A, Cheap M R (e i) (e j) := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  have near (i : I) (hi : i∉A) : ∃ j∈A, Blocked M e R i j := by
    rcases cover i with h|h|h
    · exact (hi h).elim
    · exact ⟨x,hx,(ab x hx i h).rev⟩
    · exact ca i h
  refine ⟨fun i hi j hj => twoWalk paint (ab i hi y hy) (ab j hj y hy).rev,?_⟩
  intro i hi j hj
  obtain ⟨p,hp,u⟩:=near i hi
  obtain ⟨q,hq,v⟩:=near j hj
  exact fourWalk paint u (ab p hp y hy) (ab q hq y hy).rev v.rev

omit [Fintype Q] [DecidableEq Q] in
theorem indirectCliques {M : DFA α Q} {e : I→Q} {R T : ℕ} (rt : R≤T)
    (paint : OddCycle.Paint M e 6 R)
    (A B C : Finset I) (a : A.Nonempty) (b : B.Nonempty) (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C)
    (ab : ∀ i∈A, ∀ j∈B, ∃ z, Blocked M e R i z ∧ Blocked M e R z j)
    (ca : ∀ z∈C, ∃ i∈A, Blocked M e R z i)
    (cb : ∀ z∈C, ∃ i∈B, Blocked M e R z i)
    (cheap : ∀ i∈A, ∀ j∈B, Cheap M T (e i) (e j)) :
    Clique M e T C ∧ ∀ i∉C, ∀ j∉C, Cheap M T (e i) (e j) := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  constructor
  · intro i hi j hj
    obtain ⟨p,hp,u⟩:=ca i hi
    obtain ⟨q,hq,v⟩:=cb j hj
    obtain ⟨z,e₁,e₂⟩:=ab p hp q hq
    exact inc (fourWalk paint u e₁ e₂ v.rev) rt
  intro i hi j hj
  have parts (i : I) (hi : i∉C) : i∈A ∨ i∈B := by
    rcases cover i with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hi h).elim
  rcases parts i hi with u|u <;> rcases parts j hj with v|v
  · obtain ⟨m,e₁,e₂⟩:=ab i u y hy
    obtain ⟨n,e₃,e₄⟩:=ab j v y hy
    exact inc (fourWalk paint e₁ e₂ e₄.rev e₃.rev) rt
  · exact cheap i u j v
  · exact (cheap j v i u).symm
  · obtain ⟨m,e₁,e₂⟩:=ab x hx i u
    obtain ⟨n,e₃,e₄⟩:=ab x hx j v
    exact inc (fourWalk paint e₂.rev e₁.rev e₃ e₄) rt

#print axioms crossCut
#print axioms directCliques
#print axioms indirectCliques
end LongReturns.Window55
