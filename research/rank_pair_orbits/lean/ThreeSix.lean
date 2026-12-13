import TripleTest
import TwoTail57

/-! A hard connection to the three-point orbit lowers the triple price.
The test is at a much smaller budget than the final pair budget. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55
open SplitWindow (inc Invar relax)
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
set_option maxHeartbeats 1900000 in
theorem threeSix (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (v : List α) (x y : I)
    (hit : ret M e c v x=ret M e c v y) (st : Invar M e c k ({x,y}:Finset I))
    (A C : Finset I) (ca : Cell M e c k A) (cc : Cell M e c k C)
    (cover : ∀ i,i∈A ∨ i∈C ∨ i∈({x,y}:Finset I)) (sa : A.card=3) (sc : C.card=6)
    (D : ℕ) (p4 : PairIn M 4 D) (T : ℕ) (cost : D+v.length+1+2*(k+1)≤T)
    (high : ∃ i∈A,∃ j∈({x,y}:Finset I),Blocked M e T i j) :
    PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q) := by
  let B:=({x,y}:Finset I)
  let E:=D+v.length+1+5*(k+1)
  have spokes:=collapseEdge entry hit st ca (P:=D) (by rw [sa];exact cost) high
  have price : Cheap M E (e x) (e y) :=
    pushReturn entry v (P:=0) (by omega) (by rw [hit];exact Cheap.refl _ _ _)
  have cheap : Clique M e E B := by
    intro i hi j hj
    simp only [B,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact price
    · exact price.symm
    · exact Cheap.refl _ _ _
  apply tripleCount M hs reach a e c onto entry E B (by simp [B]) cheap
  by_cases cross : ∃ i∈C,∃ j∈B,Blocked M e E i j
  · have more:=collapseEdge entry hit st cc (P:=D) (T:=E) (by rw [sc]) cross
    left
    intro g hard
    by_contra! none
    apply noTriple entry v p4 (show D+v.length+1≤E by omega) g (ret M e c v x) _ hard
    intro i
    rcases cover (g i) with s | t | u
    · exact spokes _ s
    · exact more _ t
    · exact (none i u).elim
  have clique : Clique M e E A := by
    let b : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sa])).symm
    let g (i : Fin 3) := (b i).val
    have no:=noTriple entry v p4 le_rfl g (ret M e c v x) (fun i => spokes _ (b i).property)
    unfold Blocked at no
    push Not at no
    obtain ⟨i,j,ne,h⟩:=no
    exact tripleEdge entry perm ca sa (b i).property (b j).property
      (fun eq => ne (b.injective (Subtype.ext eq))) h (by omega)
  right
  intro g hard i hi
  have rest (j : Fin 3) (ne : j≠i) : g j∈A := by
    rcases cover (g j) with s|t|u
    · exact s
    · exact (cross ⟨_,t,_,hi,hard j i ne⟩).elim
    · exact (hard j i ne (cheap _ u _ hi)).elim
  obtain ⟨j,m,jm⟩:=show ∃ j : Fin 3,∃ m : Fin 3,j≠i ∧ m≠i ∧ j≠m from by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  exact hard j m jm.2.2 (clique _ (rest j jm.1) _ (rest m jm.2.1))

theorem twoOrbits (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (k : ℕ) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (v : List α) (vd : v.length+1≤2*(k+1)) (x y : I) (ne : x≠y)
    (hit : ret M e c v x=ret M e c v y) (st : Invar M e c k ({x,y}:Finset I))
    (A C : Finset I) (ca : Cell M e c k A) (cc : Cell M e c k C)
    (cover : ∀ i,i∈A ∨ i∈C ∨ i∈({x,y}:Finset I)) (size : A.card+C.card=9)
    (P D : ℕ) (p3 : PairIn M 3 P) (p4 : PairIn M 4 D) (le : D≤P) :
    PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q) ∨
    PairIn M 2 (P+10*(k+1)+Fintype.card Q) := by
  by_cases early : PairIn M 3 (D+v.length+1+5*(k+1)+Fintype.card Q)
  · exact .inl early
  right
  apply twoTail M hs reach a e c onto entry k perm v vd x y ne hit st A C ca cc cover size
    P p3 _ le_rfl
  intro U V sides us vs high _ _
  exfalso
  apply early
  rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact threeSix M hs reach a e c onto entry k perm v x y hit st U V ca cc cover
      us vs D p4 _ (by omega) high
  · exact threeSix M hs reach a e c onto entry k perm v x y hit st U V cc ca
      (fun i => by have := cover i;tauto) us vs D p4 _ (by omega) high

#print axioms threeSix
#print axioms twoOrbits
end LongReturns.Window57
