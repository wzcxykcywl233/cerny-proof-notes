import Close74

/-! Proper components: a 5183-step bound. At 72 states the fixed pair needs only radius 22, so the compatible cut estimate alone suffices. -/
namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven Window55 Row56
open SplitWindow (Invar ball relax reflectHoles lateSwitch)
variable {α Q : Type}

set_option maxHeartbeats 1500000 in
private theorem tests72 (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I)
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
theorem smallNine72 [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : I→Q) (c : Q→I) (ei : Function.Injective e) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (x y : I) (ne : x≠y) (hit : ret M e c v x=ret M e c v y)
    (k L : ℕ) (size : Fintype.card Q=72)
    (rows : (k=6 ∧ L=61) ∨ (k=7 ∧ L=59) ∨ (k=8 ∧ L=58))
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (st : Invar M e c k {x,y})
    (no : ¬Cell M e c k ({x,y} : Finset I)ᶜ)
    (fx : ∀ u : List α,u.length ≤ 3 → ret M e c u x=x)
    (fail : ¬PairIn M 10 (L+v.length+3)) (C : ℕ) (p10 : PairIn M 10 C) :
    (∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ) ∨
    PairIn M 9 (C+v.length+2+2*(30-k+1)) := by
  let split := ∃ A D : Finset I, Cell M e c k A ∧ Cell M e c k D ∧
      A.card+D.card=9 ∧ Disjoint A D ∧ A ∪ D=({x,y} : Finset I)ᶜ
  let cost:=C+v.length+2+2*(30-k+1)
  let cuts (t : ℕ):=∀ z∈({x,y}:Finset I),
    ∃ i∈univ.erase z,∃ u : List α,u.length ≤ t ∧ ret M e c u i∉univ.erase z
  have run (l t H : ℕ) (lk : l ≤ k) (kh : k ≤ H) (hl : t+H+1 ≤ L) (upper : H ≤ 30-k)
      (room : Fintype.card Q<11+2*k+l+2*H)
      (fix : ∀ u : List α,u.length ≤ l → ret M e c u x=x)
      (tests : cuts t) : split ∨ PairIn M 9 cost := by
    obtain ⟨vr,pres⟩:=tests72 M a e c entry v x y ne hit t H L hl tests fail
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
    apply run 3 k (30-k) (by omega) (by omega) (by omega) le_rfl (by omega) fx
    intro z hz
    rcases mem_insert.mp hz with eq|eq
    · rw [eq]
      exact ⟨y,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,w,wl,by rw [left];simp⟩
    rw [mem_singleton.mp eq]
    exact ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,w,wl,by rw [right];simp⟩
  rcases pairOrAll M reach e c ei onto k k (62-4*k) le_rfl (by omega) (by omega)
      perm x y ne fixed st no with p|all
  · exact Or.inl p
  apply run k (62-4*k) 22 le_rfl (by omega) (by omega) (by omega) (by omega) fixed
  intro z _
  apply all
  · apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  exact fun eq => notMem_erase z univ (by rw [eq];exact mem_univ _)

#print axioms smallNine72
end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 2200000 in
theorem bottom72 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q=72) (hi : v.length≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5183 := by
  let d:=v.length
  let k:=d-1
  let L:=if d=7 then 61 else if d=8 then 59 else 58
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have ten : PairIn M 10 (d+65) := by
    apply relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  have easy (C : ℕ) (cost : 14*d+19*C≤1460) (p : PairIn M 10 C) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5183 := by
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact ⟨w,hw,by omega⟩
  by_cases first : d≤6
  · exact easy _ (by omega) ten
  have rows : (k=6 ∧ L=61) ∨ (k=7 ∧ L=59) ∨ (k=8 ∧ L=58) := by
    unfold L
    split
    · omega
    split <;> omega
  by_cases fail : PairIn M 10 (L+v.length+3)
  · exact easy _ (by omega) fail
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have fixed:=Row56.oneHole M hs reach a e c onto entry (by decide) v x y ne hit k 3 L
    (by omega) (by omega) (by rw [Fintype.card_fin];omega) perm fail
  have fx (u : List α) (ul : u.length≤3) := (fixed u ul).1
  have st : Invar M e c k {x,y}:=Row56.dynamicPair M reach a e c onto entry (by decide)
    v x y ne hit k L (by omega) (by rw [Fintype.card_fin];omega) perm
    (fun u ul => fixed u (by omega)) fail
  by_cases via : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c k A ∧ Cell M e c k C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=({x,y} : Finset (Fin 11))ᶜ
  · obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth
      bad earlier x y ne hit 0 (by decide) (.inl rfl) k (by omega) (by omega) (.inr ⟨st,via⟩)
    exact ⟨w,hw,by omega⟩
  have no : ¬Cell M e c k ({x,y} : Finset (Fin 11))ᶜ :=
    fun yes => via (fun neg => (neg yes).elim)
  rcases smallNine72 M reach a e c ei onto entry v x y ne hit k L eq rows perm st no fx fail _ ten
    with parts|price
  · exact (via (fun _ => parts)).elim
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

#print axioms bottom72
end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


open SplitWindow (ball cutCapacity doubleCutCapacity reflectHoles)

def Plan72 (n d t h m H : ℕ) : Prop :=
  13≤d ∧ 12≤ m ∧ m≤d-1 ∧ m≤13 ∧ h+m+1+(d-1)≤n-10 ∧ h+m<2*(d-1) ∧
  4≤t ∧ t≤10 ∧ 40*d≤768+18*min t 6 ∧
  ((m=13 ∧ 17≤d) ∨
    (m≤H ∧ 2*H+1≤n-10-h ∧ n<11+3*m+(n-10-h-H-1) ∧ n<11+2*m+2*H ∧
      46*d+26*H≤1018+19*t))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem large72 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (eq : Fintype.card Q≤72) (t h m H : ℕ) (plan : Plan72 (Fintype.card Q) v.length t h m H)
    (ten : PairIn M 10 (v.length+Fintype.card Q-7-t))
    (miss : ¬PairIn M 10 (v.length+Fintype.card Q-7-h)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5183 := by
  obtain ⟨lo,bm,md,mt,budget,volume,tl,th,close,cases'⟩:=plan
  let d:=v.length
  let k:=d-1
  let L:=Fintype.card Q-10-h
  have perm (u : List α) (ul : u.length≤k) := earlier u (by omega)
  have good (u : List α) (ul : u.length≤ m) := earlier u (by omega)
  have fail : ¬PairIn M 10 (L+v.length+3) := by
    rw [show L+v.length+3=v.length+Fintype.card Q-7-h by omega]
    exact miss
  have collide : ∃ x y,x≠y ∧ ret M e c v x=ret M e c v y := by
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨x,y,hit,ne⟩:=bad
    exact ⟨x,y,ne,hit⟩
  obtain ⟨x,y,ne,hit⟩:=collide
  let B:Finset (Fin 11):={x,y}
  let Via (s : ℕ):= ¬Cell M e c s Bᶜ →
      ∃ A C : Finset (Fin 11), Cell M e c s A ∧ Cell M e c s C ∧
      A.card+C.card=9 ∧ Disjoint A C ∧ A ∪ C=Bᶜ
  have last (s : ℕ) (lb : 12≤ s) (ub : s≤k)
      (route : (¬Trans M e c s ∧ Two M e c s s) ∨ (Invar M e c s B ∧ Via s)) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5183 := by
    obtain ⟨w,hw,wl⟩:=closedPrice M hs a size reach e c ei onto entry v (by omega) depth bad
      earlier x y ne hit (min t 6) (by omega) (.inr (relax ten (by omega)))
      s (by omega) (by omega) route
    exact ⟨w,hw,by omega⟩
  rcases Row56.switchOrCell M reach a e c onto entry v x y ne hit m k (L-m-1) L
    md (by omega) (by omega) (by omega) perm fail with st|two
  case inr => exact last k (by omega) le_rfl (.inl two)
  by_cases via : Via m
  · exact last m bm md (.inr ⟨st,via⟩)
  have no : ¬Cell M e c m Bᶜ := fun yes => via (fun neg => (neg yes).elim)
  rcases cases' with ⟨rfl,big⟩|⟨mh,hl,cap,smaller,payable⟩
  · rcases Row56.risePair M a e c entry v x y ne hit k L (by omega) (by omega)
        perm st fail with fx|rise
    · exact (via (pairCells M reach e c ei onto 13 13 le_rfl (by omega)
        good x y ne fx st)).elim
    have bc : B.card=2:=card_pair ne
    have bp : B≠univ:=by intro he;rw [he,card_univ,Fintype.card_fin] at bc;omega
    have price:=(SplitWindow.growBall M reach e c ei onto 16 B
      (card_pos.mp (by omega)) bp rise).trans (card_le_card (SplitWindow.ballInside M e c 16 rise))
    have pen : Fintype.card Q+2<11+3*16+(SplitWindow.pool c {x,y}).card := by
      change Fintype.card Q+2<11+3*16+(SplitWindow.pool c B).card
      omega
    exact last 16 (by decide) (by omega) (.inr ⟨rise,fun out =>
      pairCellsOfPrice M reach e c ei onto 16 (fun u ul => perm u (by omega))
        x y ne rise out pen⟩)
  rcases freeLower M reach e c ei onto m good x y ne st no with parts|mass
  · exact (via (fun _ => parts)).elim
  have exit (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) :
      ∃ i∈U,∃ u : List α,u.length≤L-H-1 ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ctr:=cutCapacity M reach e c onto m (L-H-1) (by omega) good U un up stuck
    omega
  obtain ⟨vr,pres⟩:=allPres M a e c entry v x y ne hit (L-H-1) H L (by omega) exit fail
  have out (U : Finset (Fin 11)) (un : U.Nonempty) (up : U≠univ) (same : x∈U ↔ y∈U) :
      ∃ i∈U,∃ u : List α,u.length≤H ∧ ret M e c u i∉U := by
    by_contra! stuck
    have ui : Invar M e c H U := fun w wl =>
      reflectHoles _ x y ne (pres w wl) U same (fun i hi => stuck i hi w wl)
    have ctr:=doubleCutCapacity M reach e c onto m H mh U un up ui
    omega
  have price:=quotient9 M a e c ei entry v x y ne hit vr H pres out _ ten
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  obtain ⟨z,zl,rz⟩:=Prices56.advance M 10 _ ten _ r10
  obtain ⟨w,hw,wl⟩:=Prices56.nineCosts M hs (by omega) [a] _ z rank r10 rz _ price
  simp only [List.length_cons,List.length_append,List.length_nil] at wl zl
  exact ⟨w,hw,by omega⟩

#print axioms large72
end LongReturns.Window57

namespace LongReturns.Window57
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven LowWord.Reuse Window55 Seven56 OddCycle
open SplitWindow (inc relax Invar)
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem table72 (n d : ℕ) (lb : 67≤n) (ub : n≤72) (depth : d≤(n-11)/3+1) (P : ℕ → Prop) (bot : 10≤d) (top : d≤21)
    (base : P 0)
    (easy : ∀ h : ℕ, h≤28 → 33*d≤225+19*h → ¬ P h)
    (pay : ∀ t h m l H : ℕ, P t → Fits n d 5183 t h m l H → P h)
    (large : ∀ t h m H : ℕ,P t → Plan72 n d t h m H → P h) : False := by
  by_cases small : d≤16
  · interval_cases d
    · have p6:=pay 0 6 9 2 21 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      exact easy 6 (by decide) (by decide) p6
    · have p5:=pay 0 5 10 4 19 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      have p8:=pay 5 8 10 1 21 p5 ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      exact easy 8 (by decide) (by decide) p8
    · have p4:=pay 0 4 11 6 17 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      have p9:=pay 4 9 11 1 20 p4 ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      exact easy 9 (by decide) (by decide) p9
    · have p4:=pay 0 4 12 7 16 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      apply easy 11 (by decide) (by decide)
      apply large 4 _ 12 19 p4
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
    · have p4:=pay 0 4 13 8 14 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      have p7:=pay 4 7 13 5 16 p4 ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      apply easy 13 (by decide) (by decide)
      apply large 7 _ 12 19 p7
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
    · have p4:=pay 0 4 14 9 0 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
      have p9:=pay 4 9 14 4 15 p4 ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
      apply easy 15 (by decide) (by decide)
      apply large 9 _ 12 19 p9
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
    · have p4:=pay 0 4 15 10 0 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
      have p10:=pay 4 10 15 4 0 p4 ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
      apply easy 16 (by decide) (by decide)
      apply large 10 _ 13 18 p10
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨by omega,by omega,by omega,by omega,by omega⟩⟩
  have six : P 6 := by
    by_cases low : d≤20
    · exact pay 0 6 13 9 0 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
    exact pay 0 6 12 9 0 base ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  apply easy (2*d-16) (by omega) (by omega)
  apply large 6 _ 13 0 six
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    .inl ⟨rfl,by omega⟩⟩

set_option maxHeartbeats 2300000 in
theorem fromTen72 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (size : 64≤Fintype.card Q)
    (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11→Q) (c : Q→Fin 11) (ei : Function.Injective e)
    (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (depth : v.length≤(Fintype.card Q-11)/3+1)
    (bad : ¬Function.Injective (ret M e c v))
    (earlier : ∀ u : List α,u.length<v.length → Function.Injective (ret M e c u))
    (r10 : (univ.image (fun q => M.evalFrom q (a::(v++[a])))).card≤10)
    (lb : 67≤Fintype.card Q) (eq : Fintype.card Q≤72) (lo : 10≤v.length) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5183 := by
  let d:=v.length
  let P:=fun t : ℕ => PairIn M 10 (d+Fintype.card Q-7-t)
  have rank : (univ.image (fun q => M.evalFrom q [a])).card≤11 := by
    have sub : univ.image (fun q => M.evalFrom q [a]) ⊆ univ.image e := by
      intro t ht
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨c q,mem_univ _,(entry q).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have base : P 0 := by
    apply relax (start M hs _ 10 (by decide) (by omega) r10)
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  by_contra slow
  apply table72 _ d lb eq depth P lo (by omega) base
  · intro h hl cost p
    obtain ⟨w,hw,wl⟩:=Prices56.withTen56 M hs (by omega) [a] _ rank r10 _ p
    simp only [List.length_cons,List.length_append,List.length_nil] at wl
    exact slow ⟨w,hw,by omega⟩
  · intro t h m l H p fit
    by_contra no
    apply slow
    apply pay M hs a size reach e c ei onto entry v depth bad earlier r10 5183 t h m l H
    · exact fit
    · exact p
    · exact no
  intro t h m H p fit
  by_contra no
  exact slow (large72 M hs a size reach e c ei onto entry v depth bad earlier r10 eq t h m H fit p no)

#print axioms table72
#print axioms fromTen72
end LongReturns.Window57
