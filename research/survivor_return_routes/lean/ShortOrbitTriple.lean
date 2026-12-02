import ExpandedEdgeTarget
import ParamEdgeRoute
import IndependentTriple
import WeightedEdgeRoute
import TripleMergeTools

/-! A physical three-point configuration at a six-point rank-five gate admits
a uniform compression bound from positive edge-orbit radii. -/
namespace ShortOrbitTriple
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix RegularSixEdges TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-- Positive inverse distance on the kernel edge orbit. In the bipartite clause
the target is mixed, contains an orbit edge, and the ambient cut has two triples. -/
def Radii (A : Set Perm) : Prop :=
  (∀ K T : Edge,K.card=2 → T.card=3 → (∃ U∈orbitEdges A K,U⊆T) →
      ∃ w : List A,w.length≤7 ∧ pre A K w⊆T) ∧
  (∀ K T V : Edge,K.card=2 → T.card=3 → V.card=3 → orbitEdges A K⊆SmallEdgeRoute.cross T →
      V≠T → V≠Tᶜ → (∃ U∈orbitEdges A K,U⊆V) →
      ∃ w : List A,w.length≤5 ∧ pre A K w⊆V)

theorem shorten {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (N P H B : ℕ) (ge : 3≤N) (n : Fintype.card Q≤N) (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (A : Set Perm) (rr : Radii A)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (raw : ∀ w : List A,∃ u : List α,u.length≤P*w.length ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (hl : h.length≤H) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (rank : (univ.image s).card=5) (x y : I) (ne : x≠y) (hit : s x=s y) (T : Edge) (tc : T.card≤3)
    (c1 : 7*P+H≤B) (c2 : 6*P+2*H≤B) (c3 : N-1+5*P+H≤B) :
    ∃ u : List α,u.length≤B ∧ (T.image (fun i => M.evalFrom (e i) u)).card≤2 := by
  classical
  by_cases low : T.card≤2
  · exact ⟨[],by simp,card_image_le.trans low⟩
  have tr : T.card=3 := by omega
  let K : Edge := {x,y}
  let E := orbitEdges A K
  have ke : K.card=2 := card_pair ne
  have valid (U : Edge) (hu : U∈E) : U.card=2 := (EdgeOrbitSix.size _ _ U hu).trans ke
  have cheapEnd (V : Edge) (sz : V.card≤3) (b : ℕ)
      (found : ∃ w : List A,w.length≤b ∧ pre A K w⊆V) :
      ∃ u : List α,u.length≤P*b+h.length ∧ (V.image (fun i => M.evalFrom (e i) u)).card≤2 := by
    obtain ⟨w,wl,into⟩ := found
    obtain ⟨u,ul,act⟩ := raw w
    exact ⟨u++h,by rw [List.length_append];have := Nat.mul_le_mul_left P wl;omega,on_edge M e A x y ne h s gate hit V sz w u act into⟩
  by_cases admissible : ∃ U∈E,U⊆T
  · obtain ⟨u,ul,two⟩ := cheapEnd T tc 7 (rr.1 K T ke tr admissible)
    exact ⟨u,by rw [Nat.mul_comm P 7] at ul;omega,two⟩
  have free := (indep_iff E valid T).mpr admissible
  obtain ⟨d,reg⟩ := regular A K reach
  have inside : E⊆SmallEdgeRoute.cross T := IndependentTriple.cross_all E valid d reg T tr free
  have smallEnd (V : Edge) (sz : V.card=3) (nt : V≠T) (nc : V≠Tᶜ) (ok : ∃ U∈E,U⊆V) :
      ∃ u : List α,u.length≤P*5+h.length ∧ (V.image (fun i => M.evalFrom (e i) u)).card≤2 :=
    cheapEnd V sz.le 5 (rr.2 K T V ke tr sz inside nt nc ok)
  by_cases many : 2≤d
  · obtain ⟨V,side,nt,nc⟩ := IndependentTriple.gate_side T tr s rank
    obtain ⟨u,ul,land⟩ : ∃ u : List α,u.length≤P ∧ Lands M e T u V := by
      rcases side with rfl|rfl
      · exact ⟨[],by simp,fun i hi => ⟨i,hi,rfl⟩⟩
      · obtain ⟨b,eq⟩ := IndependentTriple.swap_side A K T tr free d reg many reach
        obtain ⟨u,ul,ac⟩ := raw [b]
        exact ⟨u,by simpa using ul,fun i hi => ⟨b.val i,eq ▸ mem_image_of_mem _ hi,ac i⟩⟩
    let W := V.image s
    have vt : V.card=3 := by
      rcases side with eq|eq
      · rw [eq,tr]
      · rw [eq,card_compl,Fintype.card_fin,tr]
    have wc : W.card≤3 := card_image_le.trans vt.le
    have lands : Lands M e T (u++h) W := by
      intro i hi
      obtain ⟨j,hj,eq⟩ := land i hi
      exact ⟨s j,mem_image_of_mem _ hj,by rw [DFA.evalFrom_of_append,eq,gate]⟩
    by_cases lowW : W.card≤2
    · have t := glue M e T W (u++h) [] lands (card_image_le.trans lowW)
      exact ⟨u++h,by simp;omega,by simpa using t⟩
    have eq3 : W.card=3 := by omega
    have possible : ∃ U∈E,U⊆W := by
      by_contra bad
      have sides := only_sides E d reg many T W tr eq3 free ((indep_iff E valid W).mpr bad)
      exact sides.elim nt nc
    obtain ⟨z,zl,zt⟩ := smallEnd W eq3 nt nc possible
    rw [Nat.mul_comm P 5] at zl
    exact ⟨(u++h)++z,by simp;omega,glue M e T W _ _ lands zt⟩
  have pos : 0<d := by
    have member : y∈nb E x := (mem_nb E x y).mpr ⟨ne,seed A K⟩
    rw [←reg x];exact card_pos.mpr ⟨y,member⟩
  have one (i : I) : (nb E i).card=1 := by rw [reg];omega
  obtain ⟨block,bon,only⟩ := IndependentTriple.matching E T tr free one
  let er (t : T) := e t.val
  let cr (q : Q) := block (c q)
  have sr : Function.Surjective cr := bon.comp onto
  have nt : Fintype.card T=3 := (Fintype.card_coe _).trans tr
  obtain ⟨v,vl,bad⟩ := short_fiber_collision M hs cr sr er (by omega)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,same,diff⟩ := bad
  let row (k : I) := c (M.evalFrom (e k) v)
  let W := T.image row
  have act (k : I) : M.evalFrom (e k) (v++[a])=e (row k) := by simpa [row,DFA.evalFrom_of_append] using entry (M.evalFrom (e k) v)
  have land : Lands M e T (v++[a]) W := fun k hk => ⟨row k,mem_image_of_mem _ hk,act k⟩
  have tw : W.card≤3 := card_image_le.trans tc
  have valne : i.val≠j.val := fun eq => diff (Subtype.ext eq)
  rcases only (row i.val) (row j.val) same with eq|edge
  · have lowW : W.card≤2 := loses row T tc i.val j.val i.property j.property valne eq
    have t := glue M e T W (v++[a]) [] land (card_image_le.trans lowW)
    exact ⟨v++[a],by simp;omega,by simpa using t⟩
  let U : Edge := {row i.val,row j.val}
  have ok : U⊆W := by
    exact insert_subset_iff.mpr ⟨mem_image_of_mem _ i.property,singleton_subset_iff.mpr (mem_image_of_mem _ j.property)⟩
  by_cases lo : W.card≤2
  · have t := glue M e T W (v++[a]) [] land (card_image_le.trans lo)
    exact ⟨v++[a],by simp;omega,by simpa using t⟩
  have opp := opposing E d reg T tr free _ _ edge
  have iW : row i.val∈W := mem_image_of_mem row i.property
  have jW : row j.val∈W := mem_image_of_mem row j.property
  have notT : W≠T := by
    intro eq
    exact free _ ((le_of_eq eq : W⊆T) iW) _ ((le_of_eq eq : W⊆T) jW) edge
  have notC : W≠Tᶜ := by
    intro eq
    have hi := mem_compl.mp (show row i.val∈Tᶜ from (le_of_eq eq : W⊆Tᶜ) iW)
    have hj := mem_compl.mp (show row j.val∈Tᶜ from (le_of_eq eq : W⊆Tᶜ) jW)
    exact hi (opp.mpr hj)
  obtain ⟨z,zl,zt⟩ := smallEnd W (by omega) notT notC ⟨U,edge.2,ok⟩
  rw [Nat.mul_comm P 5] at zl
  exact ⟨(v++[a])++z,by simp;omega,glue M e T W _ _ land zt⟩

#print axioms shorten
end ShortOrbitTriple
