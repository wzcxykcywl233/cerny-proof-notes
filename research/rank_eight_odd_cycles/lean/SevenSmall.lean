import Threshold
import EightLate
import SevenLate
import OddPrices
import RankSevenFromTwentyOne

/-! The joint radii keep every late branch on at most twenty states
within the budget of a proper terminal component. -/
namespace LongReturns.Window54
open Finset OrbitWindow ChromaticFive SaturatedRows LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem numeric (n d K L : ℕ) (lo : 7≤n) (hi : n≤20) (lk : L≤K) (_pos : 1≤L)
    (phys : 2*K+L≤n-1) (window : d+L≤n-4) :
    6*(d+1)+K+L+3*toll K L+3*n+lastFee n (d+1) K L≤361 := by
  unfold toll lastFee
  by_cases l : L≤6 <;> omega

theorem sevenSmallLate (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : Fin 7→Q) (c : Q→Fin 7) (entry : ∀ q,M.step q a=e (c q))
    (onto : Function.Surjective c) (ge : 7≤Fintype.card Q)
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r6 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤6)
    (hi : Fintype.card Q≤20) (vd : v.length≤Fintype.card Q-7+1)
    (late : (Fintype.card Q-7)/2+1<v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤360 := by
  obtain ⟨l,k,le,kd,all,chain,phys,win⟩:=jointMenu M reach e c v bad earlier
    (by simpa using vd) (by simpa using late)
  simp only [Fintype.card_fin] at phys win
  have upper:=numeric (Fintype.card Q) v.length (k+1) (l+1) ge hi (by omega)
    (by omega) (by omega) (by omega)
  have perm (u : List α) (h : u.length≤k) := earlier u (lt_of_le_of_lt h kd)
  obtain ⟨⟨z,zl,rz⟩,p4⟩:=bounds M hs a 7 (by decide) e c entry onto _ k le perm all chain v bad
  have p3:=reuse M hs (a::(v++[a])) 3 6 1 (by decide) (by omega) (by decide) (by decide)
    (by decide) r6 _ p4
  have p2:=tail M a e c entry _ k le perm all chain v bad kd ge
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 4 _ p4 _ rz
  obtain ⟨t,tl,rt⟩:=ChromaticFive.drop M 3 _ p3 _ ru
  obtain ⟨w,wl,rw⟩:=ChromaticFive.drop M 2 _ p2 _ rt
  exact ⟨z++u++t++w,sync_of_one M (by
    simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using rw),by
    simp only [List.length_append,List.length_cons,List.length_nil] at tl ⊢
    omega⟩

#print axioms sevenSmallLate
end LongReturns.Window54
