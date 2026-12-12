import StartThree

/-! Continue an improved third-step estimate down through the half-rank
endpoint. Both estimates use doubled prices to avoid rounding. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive LowWord
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def tariff (N i : ℕ) := 2*((i+1)*(1+N)+i*i+2)+4
def total (N j : ℕ) := 3*j*(j+1)*(1+N)+j*(j-1)*(2*j-1)+24*j

private theorem exactFee (n r i : ℕ) (lo : 3≤ i) (hi : 2*(i+1)≤r) (rn : r≤n) :
    n-min (r-(i+1)-1) (2*(r-(i+1))+1-r) = n-r+(2*i+1) := by
  rw [min_eq_right (by omega)]
  omega

theorem pricedFromThree (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r : ℕ) (rank : (univ.image (fun q => M.step q a)).card=r)
    (B : ℕ) (p : PairIn M (r-3) B) (b : 2*B≤7*(Fintype.card Q-r)+34)
    (i : ℕ) (lo : 3≤ i) (size : 2≤r-i) (hi : 2*i≤r) :
    ∃ C : ℕ,PairIn M (r-i) C ∧ 2*C+(Fintype.card Q-r)≤tariff (Fintype.card Q-r) i := by
  have rn : r≤Fintype.card Q := rank ▸ (univ.image (fun q => M.step q a)).card_le_univ
  induction i,lo using Nat.le_induction with
  | base => exact ⟨B,p,by unfold tariff;omega⟩
  | succ i lo ih =>
    obtain ⟨C,pC,ub⟩:=ih (by omega) (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at pC
    have q:=matched M hs [a] (r-(i+1)) r (by omega) (by omega) (by omega) rank _ pC
    rw [exactFee _ _ _ lo hi rn,List.length_singleton] at q
    refine ⟨_,q,?_⟩
    have recu (N : ℕ) : tariff N (i+1)=tariff N i+2*(1+(N+(2*i+1))) := by unfold tariff;ring
    rw [recu]
    omega

theorem continueThree (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (r : ℕ) (rank : (univ.image (fun q => M.step q a)).card=r)
    (z : List α) (small : (univ.image (fun q => M.evalFrom q z)).card≤r-3)
    (zl : 2*z.length≤9*(Fintype.card Q-r)+44)
    (B : ℕ) (p : PairIn M (r-3) B) (b : 2*B≤7*(Fintype.card Q-r)+34)
    (j : ℕ) (lo : 3≤j) (lt : j<r) (hi : j≤r/2+1) :
    ∃ u : List α,(univ.image (fun q => M.evalFrom q (z++u))).card≤r-j ∧
      6*(z++u).length+3*j*(Fintype.card Q-r)+6 ≤ total (Fintype.card Q-r) j := by
  induction j,lo using Nat.le_induction with
  | base =>
    refine ⟨[],by simpa using small,?_⟩
    rw [List.append_nil]
    unfold total
    omega
  | succ j lo ih =>
    obtain ⟨v,vsmall,vl⟩:=ih (by omega) (by omega)
    obtain ⟨C,pc,cl⟩:=pricedFromThree M hs a r rank B p b j lo (by omega) (by omega)
    obtain ⟨w,wl,ws⟩:=ChromaticFive.drop M _ _ pc _ vsmall
    refine ⟨v++w,?_,?_⟩
    · simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append,Nat.sub_sub,List.append_assoc] using ws
    · have recu (N : ℕ) : total N (j+1)=total N j+3*tariff N j := by
        unfold total tariff
        obtain ⟨i,eq⟩:=Nat.exists_eq_add_of_le lo
        rw [eq,show 3+i-1=i+2 by omega,show 2*(3+i)-1=2*i+5 by omega,
          show 3+i+1-1=i+3 by omega,show 2*(3+i+1)-1=2*i+7 by omega]
        ring
      rw [←List.append_assoc,List.length_append,recu,
        show 3*(j+1)*(Fintype.card Q-r)=3*j*(Fintype.card Q-r)+3*(Fintype.card Q-r) by ring]
      omega
#print axioms pricedFromThree
#print axioms continueThree
end LongReturns.OrbitWindow

