import QuotientExit
import Quotient9
import SwitchPair

/-! Any cut that admits a quick exit permits the missing label to
switch. If all cuts do, the rank-nine estimate follows directly. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
theorem allPres (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H₀ H L : ℕ) (hl : H₀+H+1≤L)
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H₀ ∧ ret M e c u i∉U)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (univ.image (ret M e c v)).card=10 ∧
    (∀ u : List α,u.length≤H → ∀ z∈({x,y}:Finset I),
      ∃ z'∈({x,y}:Finset I), (univ.erase z).image (ret M e c u)=univ.erase z') := by
  have qi : Fintype.card I=11:=Fintype.card_fin _
  have bad : ¬PairIn M (Fintype.card I-1) (L+v.length+3):= by rw [qi]; exact fail
  obtain ⟨X,xc,inj,avoid⟩:=fullExcept M a e c entry v L (by omega) bad
  have vr : (univ.image (ret M e c v)).card=10 := by
    have lower:=card_le_card (image_mono (ret M e c v) (subset_univ X))
    rw [card_image_iff.mpr inj] at lower
    have upper:=(univ.image (ret M e c v)).card_le_univ
    have lt : (univ.image (ret M e c v)).card≠(univ:Finset I).card:=by
      intro eq
      exact ne ((card_image_iff.mp eq) (mem_univ _) (mem_univ _) hit)
    rw [card_univ] at lt
    omega
  have test (w : List α) (wl : w.length≤L) :
      X.image (ret M e c w)=univ.erase x ∨ X.image (ret M e c w)=univ.erase y := by
    have ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I:=
      (congrArg (· + 1) (card_image_iff.mpr wi)).trans xc
    exact omits ne _ hit _ sz ok
  have xn : X.Nonempty:=card_pos.mp (by omega)
  have xp : X≠univ:=by intro eq;rw [eq,card_univ] at xc;omega
  obtain ⟨i,hi,w,wl,out⟩:=exit X xn xp
  have diff : X≠X.image (ret M e c w) := by
    intro same
    exact out (same ▸ mem_image_of_mem (ret M e c w) hi)
  have both (z : I) (hz : z∈({x,y}:Finset I)) :
      X=univ.erase z ∨ X.image (ret M e c w)=univ.erase z := by
    have init:=omits ne _ hit X xc inj
    have dest:=test w (by omega)
    simp only [mem_insert,mem_singleton] at hz
    grind
  refine ⟨vr,?_⟩
  intro u ul z hz
  have ch : (univ.erase z).image (ret M e c u)=univ.erase x ∨
      (univ.erase z).image (ret M e c u)=univ.erase y := by
    rcases both z hz with init|dest
    · rw [←init]
      exact test u (by omega)
    have fn : ret M e c ((w++[a])++u)=(ret M e c u) ∘ (ret M e c w) := by
      funext t
      have step : M.evalFrom (e t) (w++[a])=e (ret M e c w t) := by
        rw [DFA.evalFrom_of_append]
        exact entry _
      change c (M.evalFrom (e t) ((w++[a])++u))=c (M.evalFrom (e (ret M e c w t)) u)
      rw [DFA.evalFrom_of_append,step]
    rw [←dest,image_image,←fn]
    exact test _ (by simp;omega)
  rcases ch with h|h
  · exact ⟨x,by simp,h⟩
  exact ⟨y,by simp,h⟩

theorem allNine (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H L : ℕ) (hl : 2*H+1≤L)
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U)
    (fail : ¬PairIn M 10 (L+v.length+3)) (C : ℕ) (p10 : PairIn M 10 C) :
    PairIn M 9 (C+v.length+2+2*(H+1)) := by
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit H H L (by omega) exit fail
  exact quotient9 M a e c ei entry v x y ne hit vr H pres (fun U un up _ => exit U un up) C p10

theorem pairOrNine [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (l k H L : ℕ) (lk : l≤k) (kh : k≤H) (hl : 2*H+1≤L) (size : Fintype.card Q<11+3*k+l+H)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset I)ᶜ)
    (fail : ¬PairIn M 10 (L+v.length+3)) (C : ℕ) (p10 : PairIn M 10 C) :
    (∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ) ∨
    PairIn M 9 (C+v.length+2+2*(H+1)) := by
  rcases pairOrAll M reach e c ei onto l k H lk kh size perm x y ne fx st no with p|all
  · exact Or.inl p
  exact Or.inr (allNine M a e c ei entry v x y ne hit H L hl all fail C p10)

#print axioms allPres
#print axioms allNine
#print axioms pairOrNine
end LongReturns.Window57
