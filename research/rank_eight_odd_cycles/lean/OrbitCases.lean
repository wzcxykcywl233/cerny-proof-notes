import NoCommon
import NearWindow

/-! A collision edge either allows cheaper motions or contains a closed
short orbit, which can be used to price the next compression. -/
namespace LongReturns.Window54
open Finset OrbitWindow WeightedBallGrowth SaturatedRows ChromaticFive SplitWindow
variable {α Q I : Type} [Fintype I] [DecidableEq I]

theorem separate (M : DFA α Q) (e : I→Q) (c : Q→I) (l k : ℕ) (lk : l≤k)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (chain : Two M e c l k)
    (U : Finset I) (pos : U.Nonempty) (propU : U≠univ)
    (st : Stable (action M e c k) (fun u => u.val.length≤l) U) :
    Closed (action M e c l) U ∧
    ∀ T : Finset I,T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ := by
  classical
  let D:=action M e c k
  let p (g : Letter α k):=g.val.length≤l
  refine ⟨fun i hi g => st i hi ⟨g.val,g.property.trans lk⟩ g.property,?_⟩
  intro T tn tp closed
  have ts : Stable D p T:=fun i hi g hg => closed i hi ⟨g.val,hg⟩
  have same (V : Finset I) (vp : V≠univ) (vs : Stable D p V) (meet : (T∩V).Nonempty) : T=V := by
    have both : Stable D p (T∩V) := by
      intro i hi g gl
      have b:=mem_inter.mp hi
      exact mem_inter.mpr ⟨ts i b.1 g gl,vs i b.2 g gl⟩
    have x : T∩V=T := by
      by_contra ne
      exact chain _ _ meet (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,ne⟩) tp both ts
    have y : T∩V=V := by
      by_contra ne
      exact chain _ _ meet (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,ne⟩) vp both vs
    exact x.symm.trans y
  obtain ⟨i,hi⟩:=tn
  by_cases u : i∈U
  · exact Or.inl (same U propU st ⟨i,mem_inter.mpr ⟨hi,u⟩⟩)
  have vs : Stable D p Uᶜ := by
    intro j hj g hg
    exact mem_compl.mpr (fun h => mem_compl.mp hj
      ((reflect M e c l k lk (fun w wl => perm w (wl.trans lk)) U st g.val hg j).mp h))
  have vp : Uᶜ≠univ := by
    obtain ⟨j,hj⟩:=pos
    intro eq
    exact mem_compl.mp (show j∈Uᶜ by rw [eq];simp) hj
  exact Or.inr (same _ vp vs ⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr u⟩⟩)

theorem alternatives (M : DFA α Q) (a : α) (e : I→Q) (c : Q→I) (entry : ∀ q,M.step q a=e (c q))
    (big : 5≤Fintype.card I)
    (l k : ℕ) (lk : l≤k) (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (all : Trans M e c k) (chain : Two M e c l k)
    (v : List α) (bad : ¬ Function.Injective (ret M e c v)) :
    (Turn M e (Fintype.card I-1) (2*(l+1)+(v.length+1)) ∧
     Turn M e (Fintype.card I-2) (min (k+1+4*(l+1)) (toll (k+1) (l+1))+(v.length+1))) ∨
    ∃ (x y : I) (U : Finset I),x≠y ∧ ret M e c v x=ret M e c v y ∧
      U.Nonempty ∧ U⊆{x,y} ∧ Closed (action M e c l) U ∧
      ∀ T : Finset I,T.Nonempty → T≠univ → Closed (action M e c l) T → T=U ∨ T=Uᶜ := by
  classical
  let D:=action M e c k
  let p (g : Letter α k):=g.val.length≤l
  have cp (g : Letter α k) (hg : p g) : fee g≤l+1 := Nat.add_le_add_right hg 1
  have fp (g : Letter α k) : fee g≤k+1 := Nat.add_le_add_right g.property 1
  have inj (g : Letter α k) : Function.Injective (fun i => D.step i g) := perm g.val g.property
  let s:=ret M e c v
  have coll : ∃ x y : I,x≠y ∧ s x=s y := by
    by_contra! avoid
    exact bad (fun i j eq => by by_contra ne; exact avoid i j ne eq)
  obtain ⟨x,y,xy,hit⟩:=coll
  have ff : ({x,y}:Finset I).card=2 := card_pair xy
  by_cases h : ∃ U : Finset I,U.Nonempty ∧ U⊆{x,y} ∧ Stable D p U
  · obtain ⟨U,pos,sub,st⟩:=h
    have proper : U≠univ := by
      have le:=card_le_card sub
      intro eq
      rw [eq,card_univ] at le
      omega
    obtain ⟨cl,only⟩:=separate M e c l k lk perm chain U pos proper st
    exact Or.inr ⟨x,y,U,xy,hit,pos,sub,cl,only⟩
  have free (X : Finset I) (pos : X.Nonempty) (sub : X⊆{x,y}) (st : Stable D p X) : False :=
    h ⟨X,pos,sub,st⟩
  have gate (i : I) : M.evalFrom (e i) (v++[a])=e (s i) := by
    rw [DFA.evalFrom_of_append]
    exact entry _
  have get:=fromAvoid M e D fee inj (realize M a e c entry k) _ s gate x y xy hit
  simp only [List.length_append,List.length_singleton] at get
  left
  constructor
  · apply get
    intro H hh
    obtain ⟨i,rfl⟩:=card_eq_one.mp (show H.card=1 by omega)
    obtain ⟨w,wl,out⟩:=GenericHoles.freeEscape D fee p _ cp _ ff free i
    exact ⟨w,wl,by simpa using out⟩
  · by_cases le : k+1+4*(l+1)≤toll (k+1) (l+1)
    · rw [min_eq_left le]
      apply get
      intro H hh
      exact GenericHoles.noCommon D inj big fee p _ _ (by omega) cp fp all chain H _
        (by omega) ff free
    · rw [min_eq_right (by omega)]
      exact (turns M a e c entry big l k lk perm all chain v bad).2
#print axioms separate
#print axioms alternatives
end LongReturns.Window54
