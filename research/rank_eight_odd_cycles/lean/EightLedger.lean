import PayTail
import OrbitCases
import CoreLift

/-! A single estimate for the two kinds of collision edge. If three
successive compressions return to the eight labels, the five-cycle
can be charged at the local price as well. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive LowWord.Reuse
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def bill (n d A W J : ℕ) := 13*d+4*A+6*W+7*n+12+4*J

theorem ledger (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (e : Fin 8→Q) (c : Q→Fin 8) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (A W J : ℕ) (one : Turn M e 7 (A+(v.length+1))) (two : Turn M e 6 (W+(v.length+1)))
    (last : J=Fintype.card Q-2 ∨ Turn M e 5 (W+(v.length+1)+J)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤bill (Fintype.card Q) v.length A W J := by
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have low : (univ.image (ret M e c v)).card≤7 := by
    have up := (univ.image (ret M e c v)).card_le_univ
    by_contra! fail
    have eq : (univ.image (ret M e c v)).card=(univ : Finset (Fin 8)).card := by
      simp only [card_univ,Fintype.card_fin] at up ⊢
      omega
    exact bad (by simpa [Set.injOn_univ] using card_image_iff.mp eq)
  obtain ⟨u,X,ul,xc,lands⟩:=continueAt M e 7 _ (by decide) one (a::(v++[a])) _ low
    (fun q => ⟨_,mem_image_of_mem _ (mem_univ (c q)),by rw [DFA.evalFrom_cons,entry,gate]⟩)
  have six : (univ.image (fun q => M.evalFrom q u)).card≤6 := by
    have sub : univ.image (fun q => M.evalFrom q u) ⊆ X.image e := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := lands q
      exact mem_image.mpr ⟨i,hi,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans xc)
  have cast1 : Turn M e (Fintype.card (Fin 8)-1) (A+(v.length+1)) := by simpa using one
  have cast2 : Turn M e (Fintype.card (Fin 8)-2) (W+(v.length+1)) := by simpa using two
  obtain ⟨z,zl,z5⟩:=prefixCost M a e c entry (by decide) _ _ gate bad _ _ cast1 cast2
  simp only [Fintype.card_fin] at z5
  have p5:=LowWord.localPrice M hs [a] 5 8 (by decide) (by decide) (by decide) e c entry onto _ two
  simp only [List.length_cons,List.length_nil,List.length_append] at ul zl
  rcases last with eq|three
  · have p4:=reuse M hs [a] 4 8 1 (by decide) (by omega) (by decide) (by decide) (by decide) rank.le _ p5
    have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) six _ p4
    have p2:=OddCycle.eightLocal M hs e c [a] entry _ _ (A+(v.length+1)) p3 p5 (by
      intro T tc
      obtain ⟨w,f,wl,app,i,hi,j,hj,ne,hit⟩:=one T tc
      exact ⟨i,hi,j,hj,ne,w,wl,by rw [app,app,hit]⟩)
    obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z z5
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by unfold bill;omega⟩
  · have p4:=LowWord.localPrice M hs [a] 4 8 (by decide) (by decide) (by decide) e c entry onto _ three
    have p3:=reuse M hs u 3 6 1 (by decide) (by omega) (by decide) (by decide) (by decide) six _ p4
    have p2:=OddCycle.eightTurns M hs e c [a] entry _ _ _ p3 three one
    obtain ⟨w,hw,wl⟩:=finishFive M _ _ _ _ p5 p4 p3 p2 z z5
    simp only [List.length_singleton] at wl
    exact ⟨w,hw,by unfold bill;omega⟩

def freeBill (n d K L : ℕ) := bill n d (2*L) (min (K+4*L) (toll K L)) (n-2)
def closedBill (n d K L : ℕ) := bill n d (K+L) (toll K L) (min (n-2) (4*L))

theorem lateBill (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card=8)
    (e : Fin 8→Q) (c : Q→Fin 8) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (bad : ¬Function.Injective (ret M e c v))
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤ max (freeBill (Fintype.card Q) v.length (k+1) (l+1))
        (closedBill (Fintype.card Q) v.length (k+1) (l+1)) := by
  have run:=ledger M hs ge a rank e c onto entry v bad
  rcases alternatives M a e c entry (by decide) l k lk perm all chain v bad with good|closed
  · simp only [Fintype.card_fin] at good
    obtain ⟨w,hw,wl⟩:=run _ _ _ good.1 good.2 (Or.inl rfl)
    exact ⟨w,hw,le_max_of_le_left wl⟩
  obtain ⟨x,y,U,xy,hit,pos,sub,st,only⟩:=closed
  obtain ⟨one,two⟩:=turns M a e c entry (by decide) l k lk perm all chain v bad
  simp only [Fintype.card_fin] at one two
  have gate (i : Fin 8) : M.evalFrom (e i) (v++[a])=e (ret M e c v i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have three:=SplitWindow.coreLift M a 8 (by decide) e c entry l (fun w h => perm _ (h.trans lk))
    U pos st only _ two _ (by simp) _ gate x y xy hit sub
  obtain ⟨w,hw,wl⟩:=run _ _ (min (Fintype.card Q-2) (4*(l+1))) one two (by
    by_cases le : Fintype.card Q-2≤4*(l+1)
    · exact Or.inl (min_eq_left le)
    · rw [min_eq_right (by omega)];exact Or.inr three)
  exact ⟨w,hw,le_max_of_le_right wl⟩
#print axioms ledger
#print axioms lateBill
end LongReturns.Window54
