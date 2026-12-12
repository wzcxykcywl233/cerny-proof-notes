import SevenLate
import SevenSplice

/-! Uniform routing except for two short nontransitive windows. -/
namespace LongReturns.OrbitWindow
open Finset ChromaticFive SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def cap (n : ℕ) := if n≤21 then n+379 else if n=22 then 439 else 11*((n-7)/2+1)+18*n-34

private theorem regular (n d : ℕ) (lo : 18≤n) (hi : n≤27) (short : (n-7)/2+1<d)
    (upper : d≤n-7+1) : price n d ((n-7)/2+1)≤cap n+1 := by
  simp only [price,lastFee,toll,radius,cap]
  split_ifs <;> omega

private theorem middleFee (n d : ℕ) (lo : 20≤n) (hi : n≤21) (small : 6≤d)
    (upper : d≤8) : price n d 5≤cap n+1 := by
  simp only [price,lastFee,toll,radius,cap,if_pos hi]
  omega

def Exceptional (M : DFA α Q) (a : α) (u l d D k : ℕ) :=
  ∃ (e : Fin 7→Q) (c : Q→Fin 7),Function.Injective e ∧ Function.Surjective c ∧
    (∀ q,M.step q a=e (c q)) ∧
    ∃ v : List α,¬Function.Injective (ret M e c v) ∧ d≤v.length ∧ v.length≤D ∧
    (∀ w : List α,w.length<v.length → Function.Injective (ret M e c w)) ∧
    ¬Trans M e c k ∧ u≤Fintype.card Q ∧ Fintype.card Q≤l ∧
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤11*D+18*Fintype.card Q-34)

theorem classify (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=7)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (lo : 18≤Fintype.card Q) (hi : Fintype.card Q≤27) :
    (∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤cap (Fintype.card Q)) ∨
    Exceptional M a 22 22 8 8 7 ∨ Exceptional M a 20 21 6 8 5 := by
  obtain ⟨e,c,ei,onto,entry,v,vd,bad,earlier,r6⟩:=first M hs a 7 (by decide) rank
  let k:=(Fintype.card Q-7)/2+1
  have run:=late M hs reach a e c entry onto (by omega) v bad earlier r6
  by_cases kd : k<v.length
  · have tr:=full M reach e c k (by simp [k];omega) (fun u h => earlier u (h.trans_lt kd))
    obtain ⟨w,hw,wl⟩:=run k kd (by unfold k;omega) tr
    have g:=wl.trans (regular _ _ lo hi kd vd)
    exact Or.inl ⟨w,hw,by omega⟩
  obtain ⟨w,hw,wl⟩:=SevenFrontier.sevenSix M hs (by omega) [a] _ rank.le r6
  simp only [List.length_cons,List.length_append,List.length_nil] at wl
  by_cases easy : w.length≤cap (Fintype.card Q)
  · exact Or.inl ⟨w,hw,easy⟩
  unfold k at kd
  unfold cap at easy
  by_cases n22 : Fintype.card Q=22
  · have d : v.length=8 := by simp [n22] at easy;omega
    by_cases all : Trans M e c 7
    · obtain ⟨x,hx,xl⟩:=run 7 (by omega) (by omega) all
      rw [n22,d] at xl
      have low:=xl.trans (show price 22 8 7≤cap 22 by decide)
      exact Or.inl ⟨x,hx,by rw [n22]; omega⟩
    exact Or.inr (Or.inl ⟨e,c,ei,onto,entry,v,bad,d.ge,d.le,earlier,all,n22.ge,n22.le,w,hw,by omega⟩)
  have size : 20≤Fintype.card Q ∧ Fintype.card Q≤21 ∧ 6≤v.length ∧ v.length≤8 := by
    split_ifs at easy <;> omega
  obtain ⟨ll,hh,dd,uu⟩:=size
  by_cases all : Trans M e c 5
  · obtain ⟨x,hx,xl⟩:=run 5 (by omega) (by omega) all
    have := xl.trans (middleFee _ _ ll hh dd uu)
    exact Or.inl ⟨x,hx,by omega⟩
  exact Or.inr (Or.inr ⟨e,c,ei,onto,entry,v,bad,dd,uu,earlier,all,ll,hh,w,hw,by omega⟩)

theorem squareCap (n : ℕ) (lo : 21≤n) (hi : n≤27) : cap n≤(n-1)^2 := by
  interval_cases n <;> decide

#print axioms classify
end LongReturns.OrbitWindow
