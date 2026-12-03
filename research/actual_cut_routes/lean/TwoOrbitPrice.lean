import SaturatedRaw

/-! A single costly exact pair alignment at one exceptional target mass
is charged once along the same sequence of real extensions, even if
ordinary extensions sometimes gain more than one point. -/
namespace TwoOrbitPrice
open Finset SaturatedRaw
variable {I Q A : Type*} [Fintype I] [DecidableEq I]

theorem route (M : DFA A Q) (e : I → Q) (v : List A) (start : I) (enters : ∀ q,∃ i,M.evalFrom q v=e i)
    (base extra a : ℕ)
    (step : ∀ S : Finset I,S.Nonempty → S≠univ → ∃ T : Finset I,S.card<T.card ∧
      ∃ u : List A,u.length≤base+(if S.card=a then extra else 0) ∧ ∀ i∈T,∃ j∈S,M.evalFrom (e i) u=e j) :
    ∃ w : List A,M.IsSynchronizingWord w ∧ w.length≤v.length+(Fintype.card I-1)*base+extra := by
  classical
  let credit (s : ℕ):=if s≤a then extra else 0
  have loop (d : ℕ) : ∀ S : Finset I,S.Nonempty → Fintype.card I-S.card=d → ∃ w : List A,
      w.length≤d*base+credit S.card ∧ ∀ i,∃ j∈S,M.evalFrom (e i) w=e j := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S non size
      by_cases full : S=univ
      · exact ⟨[],by simp,fun i => ⟨i,full ▸ mem_univ _,rfl⟩⟩
      obtain ⟨T,gain,u,ul,endU⟩:=step S non full
      have cap:=card_le_univ T
      have next : Fintype.card I-T.card<d := by omega
      have cost:=Nat.mul_le_mul_right base (show Fintype.card I-T.card+1≤d by omega)
      rw [Nat.succ_mul] at cost
      obtain ⟨w,wl,endW⟩:=ih _ next T (card_pos.mp (by omega)) rfl
      have potential : credit T.card+(if S.card=a then extra else 0)≤credit S.card := by
        dsimp [credit];split_ifs <;> omega
      refine ⟨w++u,by simp;omega,?_⟩
      intro i;obtain ⟨j,jt,hit⟩:=endW i;obtain ⟨k,ks,final⟩:=endU j jt
      exact ⟨k,ks,by rw [DFA.evalFrom_of_append,hit,final]⟩
  obtain ⟨w,wl,ok⟩:=loop _ {start} (singleton_nonempty _) rfl
  have pay : credit ({start} : Finset I).card≤extra := by dsimp [credit];split <;> omega
  simp only [card_singleton] at wl
  simp only [card_singleton] at pay
  refine ⟨v++w,⟨e start,?_⟩,by simp;omega⟩
  intro q;obtain ⟨i,hit⟩:=enters q;obtain ⟨j,jm,last⟩:=ok i
  rw [DFA.evalFrom_of_append,hit,last,mem_singleton.mp jm]

#print axioms route
end TwoOrbitPrice
