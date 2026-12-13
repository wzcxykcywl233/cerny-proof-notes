import OrbitSix

/-! If a cut has no affordable pair, use the cheaper triple price
both on the actual route and on the last pair. Otherwise use either
the four-point colouring or the new six-point orbit estimate. -/
namespace LongReturns.Window55
open Finset SaturatedRows ChromaticFive WeightedBallGrowth OrbitWindow SplitEleven
open SplitWindow (inc relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem signedPaint (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (B : ℕ) (U : Finset I) (pos : U.Nonempty)
    (paint : ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,col i=col j → Cheap M B (e i) (e j))
    (across : ∀ i∈U,∀ j∈Uᶜ,Cheap M B (e i) (e j)) :
    PairIn M 2 (B+Fintype.card Q) := by
  obtain ⟨col,ok⟩:=paint
  let X:=U.filter (fun i => col i=0)
  have sub : X⊆U:=filter_subset _ _
  refine pairSign M hs reach a e c onto entry B U pos X sub ?_ ?_ across
  · intro i hi j hj
    exact ok i (sub hi) j (sub hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · intro i hi j hj
    obtain ⟨a,b⟩:=mem_sdiff.mp hi
    obtain ⟨c,d⟩:=mem_sdiff.mp hj
    have ni : col i≠0:=fun eq => b (mem_filter.mpr ⟨a,eq⟩)
    have nj : col j≠0:=fun eq => d (mem_filter.mpr ⟨c,eq⟩)
    exact ok i a j c (by omega)

theorem lastPrices (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I → Q) (c : Q → I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (miss : ¬Trans M e c k) (chain : Two M e c k k)
    (x : List α) (rx : (univ.image (fun q => M.evalFrom q x)).card≤10) (ge : 11≤Fintype.card Q)
    (B C D E F : ℕ) (p3 : PairIn M 3 B) (p5 : PairIn M 5 C)
    (p4 : PairIn M 4 D) (p7 : PairIn M 7 E) (p9 : PairIn M 9 F)
    (cross : D+29*(k+1)≤B+3*(k+1))
    (room : 2*(D+Fintype.card Q)+C+E+F+x.length≤2*B+3*(k+1)+1) :
    ∃ t s : ℕ,PairIn M 3 t ∧ PairIn M 2 s ∧ t+s≤2*B+3*(k+1)+Fintype.card Q := by
  obtain ⟨U,pos,neg,small,st⟩:=smallSide M e c k perm miss
  by_cases hit : Cross M e D U
  · have across:=fill M a e c entry k perm chain U pos neg st _ hit
    have ub : U.card*Uᶜ.card-1≤29 := by
      rw [card_compl,Fintype.card_fin]
      interval_cases hU : U.card <;> decide
    have cheap (i : I) (hi : i∈U) (j : I) (hj : j∈Uᶜ) :
        Cheap M (B+3*(k+1)) (e i) (e j) :=
      inc (across i hi j hj) ((Nat.add_le_add_left (Nat.mul_le_mul_right (k+1) ub) D).trans cross)
    refine ⟨B,B+3*(k+1)+Fintype.card Q,p3,?_,by omega⟩
    by_cases tiny : U.card≤4
    · obtain ⟨col,ok⟩:=OddCycle.pull M e _ _ (OddCycle.fourPaint M B p3) U tiny
      exact signedPaint M hs reach a e c onto entry _ U pos
        ⟨col,fun i hi j hj eq => inc (ok i hi j hj eq) (by omega)⟩ cheap
    have uc : Uᶜ.card=6 := by rw [card_compl,Fintype.card_fin];omega
    have proper : Uᶜ≠univ := by
      intro eq
      rw [eq,card_univ,Fintype.card_fin] at uc
      contradiction
    have other:=dual M e c k perm U st
    have whole (S : Finset I) (sn : S.Nonempty) (sp : S⊂Uᶜ)
        (closed : SplitWindow.Closed (action M e c k) S) : False :=
      chain S Uᶜ sn sp proper (fun i hi b _ => closed i hi b) other
    have paint := orbitSix M a e c entry k perm Uᶜ uc (fun i hi b => other i hi b b.property) whole B p3
    exact signedPaint M hs reach a e c onto entry _ Uᶜ neg paint
      (fun i hi j hj => (cheap j (by simpa using hj) i hi).symm)
  have better : PairIn M 3 (D+Fintype.card Q) := by
    rcases oneSide M e ei D p4 U hit with left|right
    · exact threeCost M hs reach a e c ei onto entry D p4 U pos left hit
    have no : ¬Cross M e D Uᶜ := by
      rintro ⟨u,hu,v,hv,h⟩
      exact hit ⟨v,by simpa using hv,u,hu,h.symm⟩
    exact threeCost M hs reach a e c ei onto entry D p4 Uᶜ neg right no
  exact ⟨_,_,better,OddCycle.ten M hs (by omega) x rx _ _ _ _ better p5 p7 p9,by omega⟩
#print axioms lastPrices
end LongReturns.Window55
