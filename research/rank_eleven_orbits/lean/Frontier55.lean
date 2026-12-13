import ElevenFrom89
import ExtraPrices
import PaletteSum
import UpdatedH4
import ElevenFrom90
import ManyCut
import OrbitCount
import PrimePrice
import EvenOrbit
import AffineSum
import FourOrbit
import BoundaryCycle

/-! Strongly connected word tests and reduction to a smaller residual problem. -/
namespace LongReturns.Frontier55
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def single (m t n L : ℕ) :=
  (m≤6 ∧ 17*t+16*n≤L+57) ∨
  (m≤7 ∧ 27*t+26*n≤L+114) ∨
  (m≤8 ∧ 40*t+39*n≤L+195) ∨
  (m≤9 ∧ 60*t+59*n≤L+344) ∨
  (m≤10 ∧ 86*t+85*n≤L+555) ∨
  (m≤11 ∧ 124*t+123*n≤L+906) ∨
  (m≤11 ∧ 123*t+122*n≤L+889)

def adjacent (m k t s n L : ℕ) :=
  (m≤6 ∧ k≤5 ∧ 7*t+5*s+11*n≤L+32) ∨
  (m≤7 ∧ k≤6 ∧ 7*t+10*s+16*n≤L+54) ∨
  (m≤8 ∧ k≤7 ∧ 16*t+12*s+27*n≤L+111) ∨
  (m≤9 ∧ k≤8 ∧ 20*t+20*s+39*n≤L+184) ∨
  (m≤10 ∧ k≤9 ∧ 36*t+25*s+60*n≤L+330) ∨
  (m≤11 ∧ k≤10 ∧ 48*t+38*s+85*n≤L+526) ∨
  (m≤11 ∧ k≤10 ∧ 49*t+37*s+85*n≤L+519)

theorem payOne (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q)
    (b : List α) (L : ℕ)
    (h : single (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L := by
  rcases h with ⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩|⟨r,p⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.six M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.seven M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.eight M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.nine M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.ten M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.eleven M hs (by omega) b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=AffinePrices.eleven M hs reach (by omega) b r
    exact ⟨w,hw,by omega⟩

theorem payTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y) (ge : 11≤Fintype.card Q)
    (b u : List α) (L : ℕ)
    (h : adjacent (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤L := by
  rcases h with ⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩|⟨r,s,p⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.sixTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.sevenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.eightTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.nineTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.tenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=ExtraPrices.elevenTwo M hs (by omega) b u r s
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=AffinePrices.elevenTwo M hs reach (by omega) b u r s
    exact ⟨w,hw,by omega⟩

open SaturatedRows OrbitWindow in
theorem improved95 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : Fintype.card Q=95) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length=29) (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤8268 := by
  obtain ⟨w,hw,wl⟩:=Window55.withThree14 M hs a (by omega) reach e c ei onto entry v
    (by omega) bad earlier 1 (by omega) (by omega)
  exact ⟨w,hw,by omega⟩

def RemainingAt (q : ℕ) : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
    let n := Fintype.card Q
    let B := (n - 1)^2
    let rank := fun v : List α => (univ.image (fun q => M.evalFrom q v)).card
    let letterRank := fun a : α => (univ.image (fun q => M.step q a)).card
    13 ≤ n → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ n) →
    (¬ ∃ (a : α) (x y z : Q), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ p : List α,
      2 * (n)^2 + 9 * p.length ≤ 3 * B →
      ¬ ∃ x y z : Q, ∀ q, M.evalFrom q p = x ∨ M.evalFrom q p = y ∨ M.evalFrom q p = z) →
    (∀ a : α, 7 ≤ letterRank a) →
    (∀ v : List α, 12*v.length + 11*n - 34 ≤ B →
      6 ≤ rank v) →
    (∀ a : α,
      (20≤n → 8≤letterRank a) ∧
      (31≤n → 9≤letterRank a) ∧
      (47≤n → 10≤letterRank a) ∧
      (67≤n → 11≤letterRank a) ∧
      (96≤n → 12≤letterRank a)) →
    (∀ b : List α, ¬((rank b≤6 ∧ 18*b.length+17*n≤B+62) ∨
     (rank b≤7 ∧ 28*b.length+27*n≤B+119) ∨
     (rank b≤8 ∧ 41*b.length+40*n≤B+202) ∨
     (rank b≤9 ∧ 61*b.length+60*n≤B+351) ∨
     (rank b≤10 ∧ 87*b.length+86*n≤B+564) ∨
     (rank b≤11 ∧ 125*b.length+124*n≤B+915))) →
    (∀ b u : List α, ¬((rank b≤6 ∧ rank u≤5 ∧ 6*b.length+6*u.length+11*n≤B+32) ∨
     (rank b≤7 ∧ rank u≤6 ∧ 8*b.length+10*u.length+17*n≤B+59) ∨
     (rank b≤8 ∧ rank u≤7 ∧ 15*b.length+13*u.length+27*n≤B+111) ∨
     (rank b≤9 ∧ rank u≤8 ∧ 21*b.length+20*u.length+40*n≤B+191) ∨
     (rank b≤10 ∧ rank u≤9 ∧ 35*b.length+26*u.length+60*n≤B+330) ∨
     (rank b≤11 ∧ rank u≤10 ∧ 49*b.length+38*u.length+86*n≤B+535))) →
    (∀ a : α, q≤n → 12≤letterRank a) →
    (∀ b : List α, ¬single (rank b) b.length n B) →
    (∀ b u : List α, ¬adjacent (rank b) (rank u) b.length u.length n B) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ B

abbrev Remaining := RemainingAt 90

theorem reduce (h : Remaining) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α Q inst dec M
  dsimp only
  intro n hs reach pairs low three seven five letter old joint
  by_contra slow
  apply slow
  refine h M n hs reach pairs low three seven five letter old joint ?_ ?_ ?_
  · intro a ge
    by_contra! small
    exact slow (Window55.elevenFrom90 M hs a (by omega) ge)
  · exact fun b p => slow (payOne M hs reach (by omega) b _ p)
  · exact fun b u p => slow (payTwo M hs reach (by omega) b u _ p)

theorem reduceWithGraph (graph : Palette55.Boundary) (h : RemainingAt 89) : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α Q inst dec M
  dsimp only
  intro n hs reach pairs low three seven five letter old joint
  by_contra slow
  apply slow
  refine h M n hs reach pairs low three seven five letter old joint ?_ ?_ ?_
  · intro a ge
    by_contra! small
    exact slow (Window55.elevenFrom89 graph M hs a (by omega) ge)
  · exact fun b p => slow (payOne M hs reach (by omega) b _ p)
  · exact fun b u p => slow (payTwo M hs reach (by omega) b u _ p)

#print axioms Window55.pending95
#print axioms Window55.exactDepth
#print axioms Window55.elevenFrom95
#print axioms Window55.elevenFrom91
#print axioms Window55.elevenFrom90
#print axioms Window55.orbitMiddle
#print axioms Window55.fourSeven
#print axioms Window55.primeThreePair
#print axioms TightOdd.lastEven
#print axioms TightOdd.fromPrefix
#print axioms TightOdd.escape
#print axioms OrbitFee.manyCut
#print axioms OrbitFee.orbitCount
#print axioms payOne
#print axioms payTwo
#print axioms improved95
#print axioms reduce
#print axioms Window55.withThree14
#print axioms TightOdd.paletteStep
#print axioms TightOdd.oneExtraPair
#print axioms Palette55.route
#print axioms Palette55.topHalf
#print axioms Palette55.boundaryOfCover
#print axioms Palette55.elevenTwo
#print axioms Window55.elevenFrom89
#print axioms reduceWithGraph
end LongReturns.Frontier55
