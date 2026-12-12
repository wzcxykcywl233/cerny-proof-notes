import OddPrices
import OddSum

/-! Uniform short-word tests. The two supplied words are independent. -/
namespace LongReturns.Window54
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def single (m t n L : ℕ) :=
  (m≤6 ∧ 18*t+17*n≤L+62) ∨
  (m≤7 ∧ 28*t+27*n≤L+119) ∨
  (m≤8 ∧ 41*t+40*n≤L+202) ∨
  (m≤9 ∧ 61*t+60*n≤L+351) ∨
  (m≤10 ∧ 87*t+86*n≤L+564) ∨
  (m≤11 ∧ 125*t+124*n≤L+915)

def adjacent (m k t s n L : ℕ) :=
  (m≤6 ∧ k≤5 ∧ 6*t+6*s+11*n≤L+32) ∨
  (m≤7 ∧ k≤6 ∧ 8*t+10*s+17*n≤L+59) ∨
  (m≤8 ∧ k≤7 ∧ 15*t+13*s+27*n≤L+111) ∨
  (m≤9 ∧ k≤8 ∧ 21*t+20*s+40*n≤L+191) ∨
  (m≤10 ∧ k≤9 ∧ 35*t+26*s+60*n≤L+330) ∨
  (m≤11 ∧ k≤10 ∧ 49*t+38*s+86*n≤L+535)

theorem payOne (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (L : ℕ)
    (h : single (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L := by
  rcases h with ⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.six M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.seven M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.eight M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.nine M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.ten M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.eleven M hs (by omega) b r
    exact ⟨w,hw,by omega⟩

theorem payTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u : List α) (L : ℕ)
    (h : adjacent (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L := by
  rcases h with ⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.sixTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.sevenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.eightTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.nineTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.tenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=OddPrices.elevenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩

#print axioms payOne
#print axioms payTwo
end LongReturns.Window54
