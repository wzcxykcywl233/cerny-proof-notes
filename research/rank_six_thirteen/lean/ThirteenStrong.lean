import DepthFour
import EarlyClose
import WeightedFour
import TargetRoute
import TightPair

/-! Six images on thirteen states. The table need not specify a five-image
word, a difficult pair or any lower bound on short word ranks. -/
namespace LongReturns.ThirteenStrong
open Finset SixReturnMotion PoolBalls AdaptiveSixRoute WeightedBallGrowth EdgeOrbitSix
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem late (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (n : Fintype.card Q=13) (l : ℕ) (le : 1≤l) (ul : l≤2)
    (chain : NoChain M e c l 4) (full : ThirteenOdd.Full M e c 4)
    (v : List α) (bad : ¬Function.Injective (row M e c v)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤5*v.length+7*l+95 := by
  classical
  have coll : ∃ x y : I,x≠y ∧ row M e c v x=row M e c v y := by
    by_contra! ne
    exact bad (fun i j eq => by by_contra h;exact ne i j h eq)
  obtain ⟨x,y,xy,hit⟩ := coll
  let A := generator M e c 4
  let cheap (b : A) := b.val∈generator M e c l
  let F : Edge := {x,y}
  have ff : F.card=2 := card_pair xy
  have permit (p : A→ℕ) (move : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
      (fp : ∀ b,p b≤5) (cp : ∀ b,cheap b → p b≤l+1) :
      FourMoves.Avoid A p (3*5+(l+1)) F ∧
      (FourMoves.Avoid A p (2*(5+(l+1))) F ∨
        ∀ T : Edge,T.card=3 → ∃ w : List A,cost p w≤2*(5+(l+1))+11 ∧ pre _ F w⊆T) := by
    have obstruction := FourMoves.forced p cheap (l+1) 5 (by omega) cp fp move chain
    constructor
    · intro H hh
      by_contra! all
      have absurd := (obstruction H F hh ff (3*5+(l+1)) (by omega) all).1
      omega
    by_cases ok : FourMoves.Avoid A p (2*(5+(l+1))) F
    · exact Or.inl ok
    unfold FourMoves.Avoid at ok
    push Not at ok
    obtain ⟨H,hh,all⟩:=ok
    obtain ⟨_,rfl,stable⟩ := obstruction H F hh ff (2*(5+(l+1))) le_rfl all
    right
    intro T tc
    obtain ⟨w,wl,h⟩:=TightPair.triples p _ cheap ff (fun u hu => all u (by omega))
      move (fun b bc => (cp b bc).trans (by omega)) fp chain stable T tc
    exact ⟨w,by omega,h⟩
  obtain ⟨w,hw,wl⟩:=FourMoves.target M hs a e c entry n l 4 (by omega) chain full v bad x y xy hit
    (3*5+(l+1)) (2*(5+(l+1))) (by omega) permit
  exact ⟨w,hw,by omega⟩

theorem strong (M : DFA α Q)
    (hs : M.IsSynchronizing) (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (n : Fintype.card Q=13) (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤144 := by
  classical
  let S := univ.image (fun q => M.step q a)
  let ix : S ≃ I := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : I) : Q := (ix.symm i).val
  let c (q : Q) : I := ix ⟨M.step q a,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.step q a=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i;obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  by_cases p3 : ∀ u : List α,u.length≤3 → Function.Injective (row M e c u)
  swap
  · push Not at p3
    obtain ⟨u,ul,bad⟩ := p3
    obtain ⟨w,hw,wl⟩ := EarlyThirteen.bound M hs n reach a rank e c ei onto entry u ul bad
    exact ⟨w,hw,by omega⟩
  by_cases p4 : ∀ u : List α,u.length≤4 → Function.Injective (row M e c u)
  swap
  · push Not at p4
    obtain ⟨u,ul,bad⟩ := p4
    exact FourPool.four M hs a n reach e c ei onto entry p3 rank u ul bad
  have f4 : ThirteenOdd.Full M e c 4 := full_orbit M reach a e c ei entry 4 (by omega) p4
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs c onto e (by decide)
  have close : v.length≤8 := by simp [n] at vl;omega
  by_cases p7 : ∀ u : List α,u.length≤7 → Function.Injective (row M e c u)
  · have chain := LateSix.noChain M reach e c onto 1 4 7 (by decide) (by decide)
      (by omega) p7 ⟨v,bad⟩
    obtain ⟨w,hw,wl⟩:=late M hs a e c entry n 1 le_rfl (by decide) chain f4 v bad
    exact ⟨w,hw,by omega⟩
  push Not at p7
  obtain ⟨u,ul,loss⟩:=p7
  by_cases f3 : ThirteenOdd.Full M e c 3
  · by_cases p6 : ∀ t : List α,t.length≤6 → Function.Injective (row M e c t)
    · have chain := LateSix.noChain M reach e c onto 2 3 6 (by decide) (by decide)
        (by omega) p6 ⟨u,loss⟩
      obtain ⟨w,hw,wl⟩ := OddRoute.bound M hs a e c entry 13 n (by decide) 2 3 (by decide) chain f3 u loss
      exact ⟨w,hw,by omega⟩
    push Not at p6
    obtain ⟨t,tl,col⟩ := p6
    obtain ⟨w,hw,wl⟩ := FourMoves.fullThree M hs a e c entry n f3 t col tl
    exact ⟨w,hw,by omega⟩
  have chain := TwoPoolInheritance.inherit M reach e c ei onto 2 3 4
    (by decide) (by decide) (by omega) p4 f3
  obtain ⟨w,hw,wl⟩ := late M hs a e c entry n 2 (by decide) le_rfl chain f4 u loss
  exact ⟨w,hw,by omega⟩

#print axioms strong
end LongReturns.ThirteenStrong
