import PairOrNine
import DoubleCapacity
import LateSwitch

/-! A short swap gives two tests directly. If the pair is fixed,
the two singleton balls buy a later switch, and a very late switch
pays for a second expansion across every compatible cut. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar ball relax reflectHoles lateSwitch)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
private theorem erasuresPres (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (H₀ H L : ℕ) (hl : H₀+H+1 ≤ L)
    (exit : ∀ z∈({x,y}:Finset I),
      ∃ i∈univ.erase z,∃ u : List α,u.length ≤ H₀ ∧ ret M e c u i∉univ.erase z)
    (fail : ¬PairIn M 10 (L+v.length+3)) :
    (univ.image (ret M e c v)).card=10 ∧
    (∀ u : List α,u.length ≤ H → ∀ z∈({x,y}:Finset I),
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
  have test (w : List α) (wl : w.length ≤ L) :
      X.image (ret M e c w)=univ.erase x ∨ X.image (ret M e c w)=univ.erase y := by
    have ⟨wi,ok⟩:=avoid w wl
    have sz : (X.image (ret M e c w)).card+1=Fintype.card I:=
      (congrArg (· + 1) (card_image_iff.mpr wi)).trans xc
    exact omits ne _ hit _ sz ok
  obtain ⟨i,hi,w,wl,out⟩ : ∃ i∈X,∃ w : List α,w.length ≤ H₀ ∧ ret M e c w i∉X := by
    rcases omits ne _ hit X xc inj with init|init
    · rw [init]
      exact exit x (by simp)
    rw [init]
    exact exit y (by simp)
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

set_option maxHeartbeats 2400000 in
theorem smallNine [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (size : Fintype.card Q=74)
    (rows : (k=6 ∧ L=63) ∨ (k=7 ∧ L=61) ∨ (k=8 ∧ L=60))
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset I)ᶜ)
    (fx : ∀ u : List α,u.length ≤ 3 → ret M e c u x=x)
    (fail : ¬PairIn M 10 (L+v.length+3)) (C : ℕ) (p10 : PairIn M 10 C) :
    (∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ) ∨
    PairIn M 9 (C+v.length+2+2*(31-k+1)) := by
  let split := ∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ
  let cost:=C+v.length+2+2*(31-k+1)
  let cuts (t : ℕ):=∀ z∈({x,y}:Finset I),
    ∃ i∈univ.erase z,∃ u : List α,u.length ≤ t ∧ ret M e c u i∉univ.erase z
  have run (l t H : ℕ) (lk : l ≤ k) (kh : k ≤ H) (hl : t+H+1 ≤ L) (upper : H ≤ 31-k)
      (room : Fintype.card Q<11+2*k+l+2*H)
      (fix : ∀ u : List α,u.length ≤ l → ret M e c u x=x)
      (tests : cuts t) : split ∨ PairIn M 9 cost := by
    obtain ⟨vr,pres⟩:=erasuresPres M a e c entry v x y ne hit t H L hl tests fail
    rcases pairOrDoubleExit M reach e c ei onto l k H lk kh room perm x y ne fix st no pres with p|exit
    · exact Or.inl p
    exact Or.inr (relax (quotient9 M a e c ei entry v x y ne hit vr H pres exit C p10)
      (by unfold cost;omega))
  by_cases fixed : ∀ u : List α,u.length ≤ k → ret M e c u x=x
  swap
  · push Not at fixed
    obtain ⟨w,wl,move⟩:=fixed
    have right : ret M e c w x=y := by
      have h:=(st w wl x).mpr (mem_insert_self _ _)
      exact mem_singleton.mp ((mem_insert.mp h).resolve_left move)
    have left : ret M e c w y=x := by
      have h:=(st w wl y).mpr (by simp)
      exact (mem_insert.mp h).resolve_right (fun z => ne (perm w wl (right.trans (mem_singleton.mp z).symm)))
    apply run 3 k (31-k) (by omega) (by omega) (by omega) le_rfl (by omega) fx
    intro z hz
    rcases mem_insert.mp hz with eq|eq
    · rw [eq]
      exact ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,w,wl,by rw [left];simp⟩
    rw [mem_singleton.mp eq]
    exact ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,w,wl,by rw [right];simp⟩
  by_cases early : cuts (L-24)
  · exact run k (L-24) 23 le_rfl (by omega) (by omega) (by omega) (by omega) fixed early
  rcases pairOrAll M reach e c ei onto k k (64-4*k) le_rfl (by omega) (by omega)
      perm x y ne fixed st no with p|all
  · exact Or.inl p
  unfold cuts at early
  push Not at early
  obtain ⟨z,hz,closed⟩:=early
  have nx : (univ.erase z).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  have px : univ.erase z ≠ univ := fun eq => notMem_erase z univ (by rw [eq]; exact mem_univ _)
  have late : L-24<64-4*k := by
    obtain ⟨i,hi,w,wl,out⟩:=all _ nx px
    by_contra! small
    exact out (closed i hi w (wl.trans small))
  have k6 : k=6:=by omega
  have l63 : L=63:=by omega
  subst k L
  rcases freeLower M reach e c ei onto 6 perm x y ne st no with p|mass
  · exact Or.inl p
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (64-4*6) 22 63 (by decide) all fail
  have fy (w : List α) (wl : w.length ≤ 6) : ret M e c w y=y := by
    have h:=(st w wl y).mpr (by simp)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left (fun eq =>
      ne (perm w wl ((fixed w wl).trans eq.symm))))
  have exit (U : Finset I) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
      ∃ i∈U,∃ u : List α,u.length ≤ 22 ∧ ret M e c u i∉U := by
    by_contra! bad
    have ui : Invar M e c 22 U := by
      intro w wl
      exact reflectHoles _ x y ne (pres w wl) U same (fun i hi => bad i hi w wl)
    rcases mem_insert.mp hz with eq|eq
    · rw [eq] at closed
      exact lateSwitch M reach e c onto size mass x y ne fixed closed U un up same ui
    rw [mem_singleton.mp eq] at closed
    exact lateSwitch M reach e c onto size mass y x ne.symm fy closed U un up same.symm ui
  exact Or.inr (relax (quotient9 M a e c ei entry v x y ne hit vr 22 pres exit C p10) (by omega))

#print axioms smallNine
end LongReturns.Window57
