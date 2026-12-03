import AdjacentImagePotential
/-! Physical reachability and synchronizability of the obstruction table. -/
namespace AdjacentImageReach
open Finset SaturatedRaw AdjacentImagePotential
open scoped Classical
theorem index_lt {m : ℕ} (x : State m) : index x < m+m:=by cases x <;> simp [index] <;> omega
theorem index_inj {m : ℕ} : Function.Injective (@index m):=by
  intro x y eq
  cases x with
  | inl i => cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext eq)
    | inr j => simp [index] at eq;omega
  | inr i => cases y with
    | inl j => simp [index] at eq;omega
    | inr j => exact congrArg Sum.inr (Fin.ext (by simpa [index] using eq))
theorem point {m k : ℕ} (bound : k < m+m) : ∃x : State m,index x=k:=by
  by_cases sm : k < m
  · exact ⟨.inl ⟨k,sm⟩,rfl⟩
  · exact ⟨.inr ⟨k-m,by omega⟩,by change m+(k-m)=k;omega⟩

def does {m} (hm : 0 < m) (g : State m → State m) :=
    ∃w : List (Letter m),∀q,(table m hm).evalFrom q w=g q

theorem steps (m) (hm : 0 < m) (x y : State m) : does hm (Equiv.swap x y):=by
  classical
  have ordered (d : ℕ) (a b : State m) (le : index a ≤ index b) (gap : index b-index a=d) :
      does hm (Equiv.swap a b):=by
    induction d using Nat.strong_induction_on generalizing a b with
    | h d ih =>
      by_cases same : a=b
      · subst b;exact ⟨[],by simp⟩
      have ls : index a < index b:=lt_of_le_of_ne le (fun eq => same (index_inj eq))
      by_cases adj : index b=index a+1
      · exact ⟨[.swap a b adj],fun _ => rfl⟩
      obtain ⟨k,hk⟩:=point (m:=m) (k:=index b-1) (by have lim:=index_lt b;omega)
      have kb : index b=index k+1:=by omega
      have ka : k≠a:=fun h => by rw [h] at kb;exact adj kb
      have ba : b≠a:=Ne.symm same
      have w:=ih (index k-index a) (by omega) a k (by omega) rfl
      obtain ⟨u,hu⟩:=w
      let s : Letter m:=.swap k b kb
      refine ⟨[s]++u++[s],?_⟩
      intro q
      simp only [DFA.evalFrom_of_append,hu,DFA.evalFrom_singleton]
      change Equiv.swap k b (Equiv.swap a k (Equiv.swap k b q))=Equiv.swap a b q
      have eq : Equiv.swap k b*Equiv.swap a k*Equiv.swap k b=Equiv.swap a b:=by
        exact (Equiv.swap_mul_swap_mul_swap (Ne.symm ka) (Ne.symm ba)).trans (Equiv.swap_comm b a)
      exact Equiv.congr_fun eq q
  rcases le_total (index x) (index y) with lo|hi
  · exact ordered _ x y lo rfl
  · rw [Equiv.swap_comm];exact ordered _ y x hi rfl

theorem perms (m) (hm : 0 < m) (g : Equiv.Perm (State m)) : does hm g:=by
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[],fun _ => rfl⟩
  | swap_mul g i j _ ih =>
    obtain ⟨w,hw⟩:=ih;obtain ⟨u,hu⟩:=steps m hm i j
    exact ⟨w++u,fun q => by rw [DFA.evalFrom_of_append,hw,hu];rfl⟩

theorem lowReachable (m) (hm : 0 < m) : ∃v : List (Letter m),img (table m hm) v=low m:=by
  obtain ⟨w,act⟩:=perms m hm (Equiv.sumComm (Fin m) (Fin m))
  refine ⟨[.fold]++w,?_⟩
  ext x
  constructor
  · intro h;obtain ⟨q,_,rfl⟩:=mem_image.mp h
    rw [DFA.evalFrom_of_append,act];cases q <;> exact mem_image_of_mem _ (mem_univ _)
  · intro h;obtain ⟨q,_,rfl⟩:=mem_image.mp h
    exact mem_image.mpr ⟨.inl q,mem_univ _,by rw [DFA.evalFrom_of_append,act];rfl⟩

theorem sync (m) (hm : 0 < m) : (table m hm).IsSynchronizing:=by
  classical
  let o : Fin m:=⟨0,hm⟩
  have set (S : Finset (Fin m)) : ∃w : List (Letter m),∀j,(table m hm).evalFrom (.inr j) w=
      .inr (if j∈S then o else j):=by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | insert k S ks ih =>
      obtain ⟨w,hw⟩:=ih
      obtain ⟨u,hu⟩:=steps m hm (.inr k) (.inl o)
      refine ⟨w++u++[.fold],?_⟩
      intro j;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,hw,hu]
      change AdjacentImagePotential.fold (Equiv.swap (.inr k) (.inl o) (.inr (if j∈S then o else j)))=_
      by_cases js : j∈S
      · by_cases ko : o=k <;> simp [js,ko,AdjacentImagePotential.fold,Equiv.swap_apply_def]
      · by_cases jk : j=k <;> simp [js,jk,ks,AdjacentImagePotential.fold,Equiv.swap_apply_def]
  obtain ⟨w,hw⟩:=set univ
  refine ⟨[.fold]++w,.inr o,?_⟩
  intro x;rw [DFA.evalFrom_of_append];cases x with
  | inl j => change (table m hm).evalFrom (.inr j) w=_;simpa using hw j
  | inr j => change (table m hm).evalFrom (.inr j) w=_;simpa using hw j
#print axioms lowReachable
#print axioms sync
end AdjacentImageReach
