import LowerPrices
import HigherPrices
import WidePrices
import LongPrices
import Threshold

/-! Several routes can be tried with the same two words. The two rank
hypotheses are separate and the price can be fixed in advance. -/
namespace LongReturns.Frontier56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def single (m t n L : ℕ) : Prop :=
  (7≤n ∧ m≤7 ∧ 26*t+25*n≤L+108) ∨
  (8≤n ∧ m≤8 ∧ 38*t+37*n≤L+185) ∨
  (9≤n ∧ m≤9 ∧ 54*t+53*n≤L+296) ∨
  (10≤n ∧ m≤10 ∧ 80*t+79*n≤L+515) ∨
  (11≤n ∧ m≤11 ∧ 111*t+110*n≤L+773) ∨
  (12≤n ∧ m≤12 ∧ 162*t+161*n≤L+1298) ∨
  (13≤n ∧ m≤13 ∧ 219*t+218*n≤L+1873) ∨
  (14≤n ∧ m≤14 ∧ 308*t+307*n≤L+2946) ∨
  (9≤n ∧ m≤8 ∧ 36*t+35*n≤L+161) ∨
  (11≤n ∧ m≤10 ∧ 77*t+76*n≤L+467) ∨
  (13≤n ∧ m≤12 ∧ 157*t+156*n≤L+1198) ∨
  (15≤n ∧ m≤14 ∧ 302*t+301*n≤L+2802) ∨
  (11≤n ∧ m≤10 ∧ 76*t+75*n≤L+446) ∨
  (13≤n ∧ m≤12 ∧ 155*t+154*n≤L+1162) ∨
  (15≤n ∧ m≤14 ∧ 299*t+298*n≤L+2748)

def adjacent (m k t s n L : ℕ) : Prop :=
  (7≤n ∧ m≤7 ∧ k≤6 ∧ 8*t+9*s+16*n≤L+54) ∨
  (8≤n ∧ m≤8 ∧ k≤7 ∧ 14*t+12*s+25*n≤L+101) ∨
  (9≤n ∧ m≤9 ∧ k≤8 ∧ 18*t+18*s+35*n≤L+152) ∨
  (10≤n ∧ m≤10 ∧ k≤9 ∧ 28*t+26*s+53*n≤L+281) ∨
  (11≤n ∧ m≤11 ∧ k≤10 ∧ 41*t+35*s+75*n≤L+423) ∨
  (12≤n ∧ m≤12 ∧ k≤11 ∧ 60*t+51*s+110*n≤L+737) ∨
  (13≤n ∧ m≤13 ∧ k≤12 ∧ 91*t+64*s+154*n≤L+1105) ∨
  (14≤n ∧ m≤14 ∧ k≤13 ∧ 130*t+89*s+218*n≤L+1789) ∨
  (9≤n ∧ m≤8 ∧ k≤7 ∧ 16*t+10*s+25*n≤L+91) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 31*t+23*s+53*n≤L+260) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 65*t+46*s+110*n≤L+692) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 136*t+83*s+218*n≤L+1723) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 34*t+21*s+54*n≤L+257) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 71*t+42*s+112*n≤L+700) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 145*t+77*s+221*n≤L+1747)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem payOne (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α) (L : ℕ)
    (h : single (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.seven M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eight M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.nine M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.ten M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eleven M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelve M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteen M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteen M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenLong M hs ge b r
    exact ⟨w,hw,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem payTwo (M : DFA α Q) (hs : M.IsSynchronizing) (b u : List α) (L : ℕ)
    (h : adjacent (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.sevenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.nineTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩

theorem twelveFrom150 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤12) (ge : 150≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.twelveLong M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 150 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem thirteenFrom213 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤13) (ge : 213≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.thirteen M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 213 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem fourteenFrom292 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤14) (ge : 292≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.fourteenLong M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 292 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

#print axioms payOne
#print axioms payTwo
#print axioms twelveFrom150
#print axioms thirteenFrom213
#print axioms fourteenFrom292
end LongReturns.Frontier56
