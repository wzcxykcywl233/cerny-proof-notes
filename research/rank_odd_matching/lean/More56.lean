import Payments56
import ExtraEleven
import ExtraHigher

/-! The three-extra-label tests complement the previous single and
two-word inequalities. The longer-rank word can be chosen independently. -/
namespace LongReturns.Frontier56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def moreOne (m t n L : ℕ) : Prop :=
  (11≤n ∧ m≤10 ∧ 75*t+74*n≤L+449) ∨
  (11≤n ∧ m≤10 ∧ 74*t+73*n≤L+428) ∨
  (11≤n ∧ m≤11 ∧ 107*t+106*n≤L+735) ∨
  (13≤n ∧ m≤12 ∧ 148*t+147*n≤L+1105) ∨
  (13≤n ∧ m≤13 ∧ 213*t+212*n≤L+1836) ∨
  (15≤n ∧ m≤14 ∧ 288*t+287*n≤L+2629)

def moreTwo (m k t s n L : ℕ) : Prop :=
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 33*t+21*s+53*n≤L+260) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 36*t+19*s+54*n≤L+257) ∨
  (11≤n ∧ m≤11 ∧ k≤10 ∧ 41*t+33*s+73*n≤L+405) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 66*t+41*s+106*n≤L+654) ∨
  (13≤n ∧ m≤13 ∧ k≤12 ∧ 83*t+65*s+147*n≤L+1056) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 138*t+75*s+212*n≤L+1654)

theorem extraOne (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α) (L : ℕ)
    (h : moreOne (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩

theorem extraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (b u : List α) (L : ℕ)
    (h : moreTwo (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩

theorem twelveFrom143 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤12) (ge : 143≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.twelveExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 143 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem thirteenFrom207 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤13) (ge : 207≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 207 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem fourteenFrom281 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤14) (ge : 281≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 281 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

#print axioms extraOne
#print axioms extraTwo
#print axioms twelveFrom143
#print axioms thirteenFrom207
#print axioms fourteenFrom281
end LongReturns.Frontier56
