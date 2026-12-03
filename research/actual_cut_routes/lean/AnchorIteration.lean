import SaturatedRows
/-! Backward extension with an arbitrary invariant.  Each selected
segment is an actual member of the prescribed physical menu. -/
namespace AnchorIteration
open Finset
variable {A Q H : Type*} [DecidableEq H]

theorem pieces (M : DFA A Q) (e : H → Q) (R : Finset H) (Good : Finset H → Prop)
    (menu : List A → Prop) (L : ℕ)
    (step : ∀T : Finset H,T⊆R → Good T → T.card<R.card →
      ∃(z : List A) (U : Finset H),menu z ∧ z.length≤L ∧ U⊆R ∧ Good U ∧ T.card<U.card ∧
        ∀i∈U,∃j∈T,M.evalFrom (e i) z=e j)
    (T : Finset H) (sub : T⊆R) (good : Good T) :
    ∃words : List (List A),words.length≤R.card-T.card ∧ (∀z∈words,menu z) ∧
      words.flatten.length≤(R.card-T.card)*L ∧ ∀i∈R,∃j∈T,M.evalFrom (e i) words.flatten=e j:=by
  classical
  generalize hn : R.card-T.card=n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases equal : T=R
    · subst T;exact ⟨[],by simp,by simp,by simp,fun i h => ⟨i,h,rfl⟩⟩
    have lt : T.card<R.card:=card_lt_card (lt_of_le_of_ne sub equal)
    obtain ⟨z,U,ok,size,us,ug,grow,forward⟩:=step T sub good lt
    have ur:=card_le_card us
    have small : R.card-U.card<n:=by omega
    obtain ⟨ws,cnt,all,cost,send⟩:=ih _ small U us ug rfl
    refine ⟨ws++[z],by simp;omega,?_,?_,?_⟩
    · intro p hp;rcases List.mem_append.mp hp with hp|hp
      · exact all p hp
      · simpa using (List.mem_singleton.mp hp ▸ ok : menu p)
    · simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append]
      have lim:=Nat.mul_le_mul_right L (show R.card-U.card+1≤n by omega)
      rw [add_mul,one_mul] at lim;omega
    · intro i hi
      obtain ⟨k,hk,a⟩:=send i hi
      obtain ⟨j,hj,b⟩:=forward k hk
      exact ⟨j,hj,by simpa [DFA.evalFrom_of_append,a] using b⟩

#print axioms pieces
end AnchorIteration
