import FirstGate
import TwoTurns
import PrimeTail

/-! A synchronizing word built from a single singular return. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def price (n d k : ℕ) :=
  let S:=d+1
  let K:=k+1
  let L:=radius n 7 d+1
  6*S+K+L+3*toll K L+3*n+lastFee n S K L

theorem late (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 7≤Fintype.card Q)
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6)
    (k : ℕ) (kd : k<v.length) (lk : (Fintype.card Q-7)/3+1≤k)
    (all : Trans M e c k) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+1≤price (Fintype.card Q) v.length k := by
  obtain ⟨le,chain⟩:=window M reach 7 e c v bad earlier k kd lk
  have perm (u : List α) (h : u.length≤k) := earlier u (lt_of_le_of_lt h kd)
  obtain ⟨⟨z,zl,rz⟩,p4⟩:=bounds M hs a 7 (by decide) e c entry onto _ k le perm all chain v bad
  have p3:=reuse M hs (a::(v++[a])) 3 6 1 (by decide) (by omega) (by decide) (by decide)
    (by decide) r6 _ p4
  have p2:=tail M a e c entry _ k le perm all chain v bad kd ge
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 4 _ p4 _ rz
  obtain ⟨t,tl,rt⟩:=ChromaticFive.drop M 3 _ p3 _ ru
  obtain ⟨w,wl,rw⟩:=ChromaticFive.drop M 2 _ p2 _ rt
  exact ⟨z++u++t++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rw),by
    simp only [List.length_append,List.length_cons,List.length_nil] at tl ⊢
    simp only [price]
    omega⟩

/-- The equality case in the 27-state frontier, without assuming a counterexample. -/
theorem extreme (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (n : Fintype.card Q=27)
    (v : List α) (bad : ¬Function.Injective (ret M e c v)) (d : v.length=21)
    (perm : ∀ u : List α,u.length≤20 → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6) :
    Two M e c 1 11 ∧ (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤446) := by
  have all:=full M reach e c 11 (by simp;omega) (fun u h => perm u (by omega))
  refine ⟨noChain M reach e c 1 11 20 (by decide) (by decide) (by simp;omega) perm ⟨v,bad⟩,?_⟩
  obtain ⟨w,hw,wl⟩:=late M hs reach a e c entry onto (by omega) v bad
    (fun u h => perm u (by omega)) r6 11 (by omega) (by omega) all
  rw [n,d,show price 27 21 11=447 by decide] at wl
  exact ⟨w,hw,by omega⟩

#print axioms late
#print axioms extreme
end LongReturns.OrbitWindow
