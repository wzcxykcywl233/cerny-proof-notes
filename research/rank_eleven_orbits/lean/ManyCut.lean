import ManyOrbits

/-! A union of orbits can replace the single distinguished orbit.
Each orbit on one side only needs to be coprime to orbits across the cut.
If the number of labels is at most four times the number of orbits,
the smaller side automatically has the required size. -/
namespace LongReturns.OrbitFee
open Finset OrbitWindow SaturatedRows ChromaticFive OddCycle
variable {α Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

theorem manyCut (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (l : ℕ)
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (P : Finset (Finset I)) (two : 2≤P.card)
    (cover : ∀ i,∃ U∈P,i∈U)
    (dis : ∀ U∈P,∀ V∈P,U≠V → Disjoint U V)
    (cells : ∀ U∈P,Cell M e c l U)
    (S : Finset I) (pos : S.Nonempty) (small : S.card≤2*P.card)
    (split : ∀ U∈P,U⊆S ∨ Disjoint U S)
    (N : ℕ) (sizes : ∀ U∈P,U.card-1≤N)
    (cost : ∀ A∈P,A⊆S → ∀ V∈P,Disjoint V S → Nat.Coprime A.card V.card ∧ A.card*V.card-1≤N)
    (B : ℕ→ℕ) (price : ∀ i,i<P.card-1 → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B (P.card-1)+N*(l+1)+Fintype.card Q) := by
  classical
  let R:=oddFee B (P.card-1)
  let T:=R+N*(l+1)
  have rt : R≤T:=Nat.le_add_right _ _
  have paint : Paint M e (2*P.card) R := by
    rw [show 2*P.card=2*(P.card-1)+2 by omega]
    exact pull M e _ _ (paintOdd M B _ price)
  have sym (i j) (h : Hard M e R i j) : Hard M e R j i := fun z => h z.symm
  have nog : ∀ m,m<2*(P.card-2)+4 → ¬ClosedOdd (Hard M e R) m := by
    apply TightOdd.noShort
    intro X xc
    obtain ⟨col,ok⟩:=paint X (by omega)
    exact ⟨col,fun i hi j hj h eq => h (ok i hi j hj eq)⟩
  have move (U : Finset I) (up : U∈P) (V : Finset I) (vp : V∈P)
      (x : I) (hx : x∈U) (y : I) (hy : y∈V) (hard : Hard M e T x y) :
      ∀ i∈U,∃ j∈V,Hard M e R i j :=
    spread entry (cells U up) (cells V vp)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (l+1) (sizes U up)) R) hx hy hard
  by_cases link : ∃ i∈S,∃ j∉S,Hard M e T i j
  · obtain ⟨x,hx,y,hy,h⟩:=link
    obtain ⟨A,ap,xa⟩:=cover x
    obtain ⟨V,vp,yv⟩:=cover y
    have sub:=(split A ap).resolve_right (fun h => disjoint_left.mp h xa hx)
    have out:=(split V vp).resolve_left (fun h => hy (h yv))
    have av : A≠V := fun eq => hy (sub (eq.symm ▸ yv))
    obtain ⟨cop,bound⟩:=cost _ ap sub _ vp out
    have full : ∀ i∈A,∀ j∈V,Hard M e R i j :=
      complete entry perm (cells _ ap) (cells _ vp) cop
        (Nat.add_le_add_left (Nat.mul_le_mul_right (l+1) bound) R) xa yv h
    obtain ⟨W,pos,closed,way⟩:=expand (Hard M e R) (Hard M e T) P move cover A V
      (cells A ap).1 ap vp av
    obtain ⟨col,ok⟩:=paintFrom _ sym A V (cells _ ap).1 (cells _ vp).1
      (dis _ ap _ vp av) full _ nog W way
    apply sign M hs reach a e c onto entry T W pos col
    · intro i hi j hj eq
      apply SplitWindow.inc _ rt
      by_contra hard
      exact ok i hi j hj hard eq
    · intro i hi j hj
      by_contra hard
      exact closed i hi j hj (fun z => hard z.symm)
  obtain ⟨col,ok⟩:=paint S small
  apply sign M hs reach a e c onto entry T S pos col
  · exact fun i hi j hj eq => SplitWindow.inc (ok i hi j hj eq) rt
  · intro i hi j hj
    by_contra hard
    exact link ⟨i,hi,j,hj,hard⟩

#print axioms manyCut
end LongReturns.OrbitFee

