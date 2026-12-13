import SplitLabels
import TightOdd

/-! A proper orbit in a cycle of odd prime order has at most two
vertices. Coordinates are taken modulo the prime. -/
namespace LongReturns.PrimeOrder
open TightOdd
variable {p : ℕ} [NeZero p]

theorem inc (large : 3≤p) (i : Fin p) :
    (i+1).val=i.val+1 ∨ ((i+1).val=0 ∧ i.val+1=p) := by
  have one : (1:Fin p).val=1 := by
    rw [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add,one]
  by_cases lt : i.val+1<p
  · exact Or.inl (Nat.mod_eq_of_lt lt)
  have eq : i.val+1=p := by omega
  exact Or.inr ⟨by rw [eq,Nat.mod_self],eq⟩

theorem form (large : 3≤p) (i j : Fin p) :
    Adj i j ↔ i+1=j ∨ j+1=i := by
  have ui:=(i+1).isLt
  have uj:=(j+1).isLt
  have h:=inc large i
  have q:=inc large j
  unfold Adj
  rw [Fin.ext_iff (a:=i+1),Fin.ext_iff (a:=j+1)]
  omega

theorem notTwo (large : 3≤p) : (1:Fin p)+1≠0 := by
  have h:=inc large 1
  have one : (1:Fin p).val=1 := by
    rw [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega)]
  intro eq
  rw [eq,Fin.val_zero] at h
  omega

theorem unit (prime : Nat.Prime p) (a : Fin p) (ne : a≠0) :
    ∃ b : Fin p,b*a=1 := by
  cases p with
  | zero => exact (Nat.not_prime_zero prime).elim
  | succ p =>
    let _ : Fact (Nat.Prime (p+1)) := ⟨prime⟩
    have inv (x : ZMod (p+1)) (h : x≠0) : ∃ y : ZMod (p+1),y*x=1 :=
      ⟨x⁻¹,inv_mul_cancel₀ h⟩
    exact inv a ne

open Fin.CommRing

theorem shape (large : 3≤p) (g : Fin p → Fin p) (inj : Function.Injective g)
    (edges : ∀ i j,Adj i j → Adj (g i) (g j)) :
    (∀ i,g i=g 0+i) ∨ (∀ i,g i=g 0-i) := by
  have sign (i : Fin p) : ∃ t : Fin p,(t=1 ∨ t = -1) ∧ g (i+1)=g i+t := by
    rcases (form large _ _).mp (edges i (i+1) ((form large _ _).mpr (Or.inl rfl))) with left|right
    · exact ⟨1,Or.inl rfl,left.symm⟩
    · have e : g (i+1)+1=g i := right
      exact ⟨-1,Or.inr rfl,by rw [←e,add_neg_cancel_right]⟩
  obtain ⟨t,ht,h⟩:=sign 0
  have aux (k : ℕ) :
      g (k:Fin p) = g 0 + (k:Fin p)*t ∧ g ((k:Fin p)+1)=g (k:Fin p)+t := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.cast_succ]
      constructor
      · rw [ih.2,ih.1,add_mul,one_mul,add_assoc]
      obtain ⟨s,hs,eq⟩:=sign ((k:Fin p)+1)
      have nonzero : t+s≠0 := by
        intro he
        rw [ih.2,add_assoc _ t s,he,add_zero] at eq
        have e:=inj eq
        rw [add_assoc] at e
        exact (notTwo large) (add_left_cancel (e.trans (add_zero _).symm))
      have st : s=t := by
        by_contra diff
        apply nonzero
        rcases ht with nt|nt <;> rcases hs with ns|ns <;> simp [nt,ns] at diff ⊢
      rwa [st] at eq
  have lin (i : Fin p) : g i=g 0+i*t := by
    have e:=(aux i.val).1
    rwa [Fin.cast_val_eq_self] at e
  rcases ht with h|h
  · left
    intro i
    rw [lin i,h,mul_one]
  · right
    intro i
    rw [lin i,h,mul_neg_one,sub_eq_add_neg]

theorem rotation (prime : Nat.Prime p) (P : Fin p → Prop) (x : Fin p) (hx : P x)
    (proper : ¬∀ i,P i) (a : Fin p) (keep : ∀ i,P i → P (a+i)) : a=0 := by
  by_contra ne
  obtain ⟨b,inv⟩:=unit prime a ne
  have many (m : ℕ) : P ((m:Fin p)*a+x) := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ a,add_assoc]
      exact keep _ ih
  apply proper
  intro i
  have step:=many ((i-x)*b).val
  rwa [Fin.cast_val_eq_self,mul_assoc,inv,mul_one,sub_add_cancel] at step

open Finset

theorem smallOrbit {γ : Type} (large : 3≤p) (prime : Nat.Prime p) (D : DFA γ (Fin p)) (f : Fin p ≃ Fin p)
    (inj : ∀ a,Function.Injective (fun i => D.step i a))
    (adj : ∀ a i j,Adj i j → Adj (f.symm (D.step (f i) a)) (f.symm (D.step (f j) a)))
    (U : Finset (Fin p)) (proper : U≠univ) (cl : SplitWindow.Closed D U)
    (reach : ∀ i∈U,∀ j∈U,∃ w : List γ,D.evalFrom i w=j) :
    U.card≤2 := by
  classical
  by_cases ne : U.Nonempty
  · obtain ⟨y,hy⟩:=ne
    let x:=f.symm y
    let P (i : Fin p):=f i∈U
    have px : P x := by simp [P,x,hy]
    have pp : ¬∀ i,P i := by
      intro all
      exact proper (eq_univ_of_forall fun i => by simpa [P] using all (f.symm i))
    let g (w : List γ) (i : Fin p):=f.symm (D.evalFrom (f i) w)
    have cons (a : γ) (w : List γ) (i : Fin p) :
        g (a::w) i=g w (f.symm (D.step (f i) a)) := by simp [g,DFA.evalFrom_cons]
    have keep (w : List γ) (i : Fin p) (pi : P i) : P (g w i) := by
      induction w generalizing i with
      | nil => simpa [g] using pi
      | cons a w ih =>
        rw [cons]
        apply ih
        simpa [P] using cl _ pi a
    have mono (w : List γ) : Function.Injective (g w) := by
      induction w with
      | nil => simp [g,Function.Injective]
      | cons a w ih =>
        intro i j eq
        rw [cons,cons] at eq
        exact f.injective (inj a (f.symm.injective (ih eq)))
    have edges (w : List γ) (i j : Fin p) (h : Adj i j) : Adj (g w i) (g w j) := by
      induction w generalizing i j with
      | nil => simpa [g] using h
      | cons a w ih =>
        rw [cons,cons]
        exact ih _ _ (adj a _ _ h)
    have cases (w : List γ) : (∀ i,g w i=i) ∨ (∀ i,g w i=g w 0-i) := by
      rcases shape large _ (mono w) (edges w) with rot|rev
      · have z:=rotation prime P x px pp (g w 0) (fun i hi => by rw [←rot];exact keep w i hi)
        exact Or.inl fun i => by rw [rot i,z,zero_add]
      exact Or.inr rev
    have pair : ∃ z : Fin p,∀ w : List γ,g w x=x ∨ g w x=z := by
      by_cases h : ∃ v : List γ,∀ i,g v i=g v 0-i
      · obtain ⟨v,hv⟩:=h
        refine ⟨g v x,?_⟩
        intro w
        rcases cases w with hw|hw
        · exact Or.inl (hw x)
        have zero:=rotation prime P x px pp (g w 0-g v 0) (by
          intro i hi
          have hi':=keep w _ (keep v i hi)
          rw [hw _,hv i,show g w 0-(g v 0-i)=g w 0-g v 0+i by abel] at hi'
          exact hi')
        right
        rw [hw x,hv x,sub_eq_zero.mp zero]
      refine ⟨x,fun w => Or.inl (((cases w).resolve_right (fun e => h ⟨w,e⟩)) x)⟩
    obtain ⟨z,hz⟩:=pair
    have sub : U ⊆ {f x,f z} := by
      intro j hj
      obtain ⟨w,hw⟩:=reach _ px j hj
      have lim:=hz w
      simp only [g,hw] at lim
      simp only [mem_insert,mem_singleton]
      exact lim.imp (fun h => (f.symm_apply_eq.mp h)) (fun h => f.symm_apply_eq.mp h)
    have le:=card_le_card sub
    by_cases eq : f x=f z
    · simp [eq] at le
      omega
    simpa [card_pair eq] using le
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  decide

#print axioms smallOrbit
end LongReturns.PrimeOrder
