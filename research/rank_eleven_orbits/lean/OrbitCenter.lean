import ThreePair

/-! A radius-three ball in the difficult-pair graph can be two-coloured
as soon as every eight labels can.  Walks of length zero and one can be
padded to two and three, respectively, along any incident edge. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def WithinThree (M : DFA α Q) (e : I→Q) (R : ℕ) (x i : I) :=
  (∃ y, Blocked M e R i y ∧ Blocked M e R y x) ∨
  (∃ y z, Blocked M e R i y ∧ Blocked M e R y z ∧ Blocked M e R z x)

omit [Fintype Q] [DecidableEq Q] in
theorem sixWalk {M : DFA α Q} {e : I→Q} {R : ℕ} (paint : OddCycle.Paint M e 8 R)
    {i j k m n o p : I} (a : Blocked M e R i j) (b : Blocked M e R j k)
    (c : Blocked M e R k m) (d : Blocked M e R m n) (f : Blocked M e R n o)
    (g : Blocked M e R o p) : Cheap M R (e i) (e p) := by
  let X : Finset I := {i,j,k,m,n,o,p}
  have xc : X.card≤8 := by
    have h₁:=card_insert_le i ({j,k,m,n,o,p} : Finset I)
    have h₂:=card_insert_le j ({k,m,n,o,p} : Finset I)
    have h₃:=card_insert_le k ({m,n,o,p} : Finset I)
    have h₄:=card_insert_le m ({n,o,p} : Finset I)
    have h₅:=card_insert_le n ({o,p} : Finset I)
    have h₆:=card_insert_le o ({p} : Finset I)
    rw [card_singleton] at h₆
    unfold X;omega
  obtain ⟨col,ok⟩:=paint X xc
  have ab : col i≠col j:=fun eq => a (ok i (by simp [X]) j (by simp [X]) eq)
  have bc : col j≠col k:=fun eq => b (ok j (by simp [X]) k (by simp [X]) eq)
  have cd : col k≠col m:=fun eq => c (ok k (by simp [X]) m (by simp [X]) eq)
  have de : col m≠col n:=fun eq => d (ok m (by simp [X]) n (by simp [X]) eq)
  have ef : col n≠col o:=fun eq => f (ok n (by simp [X]) o (by simp [X]) eq)
  have fg : col o≠col p:=fun eq => g (ok o (by simp [X]) p (by simp [X]) eq)
  exact ok i (by simp [X]) p (by simp [X]) (by omega)

omit [DecidableEq Q] in
theorem centerCost (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (R : ℕ) (paint : OddCycle.Paint M e 8 R)
    (x : I) (near : ∀ i, WithinThree M e R x i) :
    PairIn M 2 (R+Fintype.card Q) := by
  classical
  let X:=univ.filter fun i => ∃ y, Blocked M e R i y ∧ Blocked M e R y x
  apply finishCut M hs reach a e c onto entry R X
  · intro i hi j hj
    obtain ⟨y,b,d⟩:=(mem_filter.mp hi).2
    obtain ⟨z,f,g⟩:=(mem_filter.mp hj).2
    exact sixWalk paint b b.rev b d g.rev f.rev
  · intro i hi j hj
    obtain ⟨y,z,b,d,f⟩:=(near i).resolve_left (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨u,v,g,k,m⟩:=(near j).resolve_left (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact sixWalk paint b d f m.rev k.rev g.rev

omit [Fintype Q] [DecidableEq Q] in
theorem attachLeaves {M : DFA α Q} {e : I→Q} {R : ℕ}
    (A B C D : Finset I) (a : A.Nonempty) (b : B.Nonempty)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : ∀ x∈A,∀ y∈B,Blocked M e R x y)
    (cb : ∀ i∈C,∃ j∈B,Blocked M e R i j)
    (out : ∀ i∈D,∃ j∉D,Blocked M e R i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨x,hx⟩:=a
  obtain ⟨y,hy⟩:=b
  have nearby (i : I) (hi : i∉D) :
      Blocked M e R i x ∨ ∃ j, Blocked M e R i j ∧ Blocked M e R j x := by
    rcases cover i with ai|bi|ci|di
    · exact Or.inr ⟨y,ab i ai y hy,(ab x hx y hy).rev⟩
    · exact Or.inl (ab x hx i bi).rev
    · obtain ⟨j,hj,q⟩:=cb i ci
      exact Or.inr ⟨j,q,(ab x hx j hj).rev⟩
    · exact (hi di).elim
  refine ⟨x,?_⟩
  intro i
  by_cases di : i∈D
  · obtain ⟨j,hj,b⟩:=out i di
    rcases nearby _ hj with f|⟨z,m,n⟩
    · exact Or.inl ⟨j,b,f⟩
    · exact Or.inr ⟨j,z,b,m,n⟩
  rcases nearby _ di with f|h
  · exact Or.inr ⟨x,y,f,ab _ hx _ hy,(ab _ hx _ hy).rev⟩
  · exact Or.inl h

#print axioms centerCost
#print axioms attachLeaves
end LongReturns.Window55
