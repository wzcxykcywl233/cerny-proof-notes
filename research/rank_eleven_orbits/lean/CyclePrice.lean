import TightOdd
import OddSum

/-! A price for the last pair whenever the short returns cannot all
preserve a common cyclic order up to reversal. The projection and
each individual return are measured in original letters. -/
namespace LongReturns.TightOdd
open Finset ChromaticFive OddCycle
variable {α Q γ : Type} {r : ℕ}

def Preserves (g : γ → Fin r → Fin r) (f : Fin r ≃ Fin r) : Prop :=
  ∀ a i j, Adj i j → Adj (f.symm (g a (f i))) (f.symm (g a (f j)))

theorem lift (M : DFA α Q) (e : Fin r→Q) (B T : ℕ)
    (paint : Paint M e (r-1) B)
    (g : γ → Fin r → Fin r)
    (realize : ∀ a,∃ w : List α, w.length≤T ∧ ∀ i,M.evalFrom (e i) w=e (g a i))
    (no : ∀ f,¬Preserves g f) :
    Paint M e r (B+T) := by
  classical
  let R (i j : Fin r) := ¬Cheap M B (e i) (e j)
  let S (i j : Fin r) := ¬Cheap M (B+T) (e i) (e j)
  have sub (i j) (h : S i j) : R i j := by
    rintro ⟨w,wl,eq⟩
    exact h ⟨w,by omega,eq⟩
  have small (X : Finset (Fin r)) (sz : X.card<r) :
      ∃ col : Fin r→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
    obtain ⟨col,ok⟩:=paint X (by omega)
    exact ⟨col,fun i hi j hj h eq => h (ok i hi j hj eq)⟩
  have colors : ∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j := by
    by_contra fail
    obtain ⟨f,cycle,chord⟩:=rigid R S (fun _ _ h p => h p.symm) (fun _ _ h p => h p.symm)
      sub small fail
    apply no f
    intro a i j adj
    apply chord
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    obtain ⟨w,wl,act⟩:=realize a
    rintro ⟨u,ul,eq⟩
    exact cycle i j adj ⟨w++u,by rw [List.length_append];omega,by
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act,act,eq]⟩
  obtain ⟨col,ok⟩:=colors
  exact fun _ _ => ⟨col,fun i _ j _ eq => by by_contra h; exact ok i j h eq⟩

variable [Fintype Q] [DecidableEq Q]

theorem final (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (e : Fin r→Q) (c : Q→Fin r) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B T : ℕ) (paint : Paint M id (r-1) B)
    (g : γ → Fin r → Fin r)
    (realize : ∀ a,∃ w : List α, w.length≤T ∧ ∀ i,M.evalFrom (e i) w=e (g a i))
    (no : ∀ f,¬Preserves g f) :
    PairIn M 2 (B+T+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _ (lift M e B T (pull M e _ _ paint) g realize no)

theorem resetOdd (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α) (h : ℕ)
    (e : Fin (2*h+3)→Q) (c : Q→Fin (2*h+3)) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B : ℕ→ℕ) (T : ℕ) (price : ∀ j,3≤j → j≤2*h+3 → PairIn M j (B j))
    (g : γ → Fin (2*h+3) → Fin (2*h+3))
    (realize : ∀ a,∃ w : List α,w.length≤T ∧ ∀ i,M.evalFrom (e i) w=e (g a i))
    (no : ∀ f,¬Preserves g f) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤2*u.length+allFee B (2*h+1)+oddFee B h+T+Fintype.card Q-1 := by
  have pos : 0<Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have paint:=paintOdd M B h (fun i hi => price _ (by omega) (by omega))
  have pair:=final M hs u e c entry _ _ paint g realize no
  have card : (univ.image (fun q => M.evalFrom q u)).card≤2*h+1+2 := by
    have sub : univ.image (fun q => M.evalFrom q u)⊆univ.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩:=mem_image.mp hx
      exact mem_image.mpr ⟨_,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨v,vl,hv⟩:=OddCycle.reduce M B (2*h+1) price _ card
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ pair _ hv
  exact ⟨u++v++t,OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1.sync_of_one M
    (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),by
      simp only [List.length_append];omega⟩

#print axioms lift
#print axioms final
#print axioms resetOdd
end LongReturns.TightOdd
