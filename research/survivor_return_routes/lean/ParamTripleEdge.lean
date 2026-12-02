import ExpandedEdgeTarget
import ParamEdgeRoute
import IndependentTriple
import WeightedEdgeRoute
import TripleMergeTools

/-! A reachable three-point configuration on a six-point rank-five gate
compresses in at most 113 original letters at the prices of the 21-state case. -/
namespace ParamTripleEdge
open Finset SixReturnMotion WeightedBallGrowth EdgeOrbitSix RegularSixEdges TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem shorten {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (N C D H B : ℕ) (ge : 3≤N) (n : Fintype.card Q≤N) (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c)
    (entry : ∀ q,M.step q a=e (c q)) (A : Set Perm) (p : A → ℕ) (cheap : A → Prop)
    (cp : ∀ b,cheap b → p b≤C) (fp : ∀ b,p b≤C+D)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (hl : h.length≤H) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (rank : (univ.image s).card=5) (x y : I) (ne : x≠y) (hit : s x=s y) (T : Edge) (tc : T.card≤3)
    (c1 : 11*C+6*D+H≤B) (c2 : C+D+2*H+7*C+4*D≤B) (c3 : N-1+8*C+4*D+H≤B) :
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
      (found : ∃ w : List A,cost p w≤b ∧ pre A K w⊆V) :
      ∃ u : List α,u.length≤b+h.length ∧ (V.image (fun i => M.evalFrom (e i) u)).card≤2 := by
    obtain ⟨w,wl,into⟩ := found
    obtain ⟨u,ul,act⟩ := raw w
    exact ⟨u++h,by rw [List.length_append];omega,on_edge M e A x y ne h s gate hit V sz w u act into⟩
  by_cases admissible : ∃ U∈E,U⊆T
  · obtain ⟨w,wl,wt⟩ := ExpandedEdgeTarget.exit A p cheap C D cp fp chain reach K T ke tr admissible
    obtain ⟨u,ul,two⟩ := cheapEnd T tc (11*C+6*D) ⟨w,wl,wt⟩
    exact ⟨u,by omega,two⟩
  have free := (indep_iff E valid T).mpr admissible
  obtain ⟨d,reg⟩ := regular A K reach
  have inside : E⊆SmallEdgeRoute.cross T := IndependentTriple.cross_all E valid d reg T tr free
  have smallEnd (V : Edge) (sz : V.card≤3) (bound : ℕ)
      (few : ((SmallEdgeRoute.cross T)\V.powersetCard 2).card≤bound)
      (ok : ∃ U∈E,U⊆V) :
      ∃ u : List α,u.length≤bound*C+((bound+1)/2)*D+h.length ∧ (V.image (fun i => M.evalFrom (e i) u)).card≤2 := by
    let S := (SmallEdgeRoute.cross T)\V.powersetCard 2
    have validS (U : Edge) (hu : U∈S) : U.card=2 := by
      obtain ⟨r,hr,him⟩ := mem_biUnion.mp (mem_sdiff.mp hu).1
      obtain ⟨t,ht,rfl⟩ := mem_image.mp him
      exact card_pair (fun e => (mem_compl.mp ht) (e ▸ hr))
    obtain ⟨w,wl,ww⟩ := ParamEdgeRoute.bound A p cheap C D bound cp fp chain K V S validS few (by
      intro U hu no
      exact mem_sdiff.mpr ⟨inside hu,fun h => no (mem_powersetCard.mp h).1⟩) ok
    exact cheapEnd V sz _ ⟨w,wl,ww⟩
  by_cases many : 2≤d
  · obtain ⟨V,side,nt,nc⟩ := IndependentTriple.gate_side T tr s rank
    obtain ⟨u,ul,land⟩ : ∃ u : List α,u.length≤C+D ∧ Lands M e T u V := by
      rcases side with rfl|rfl
      · exact ⟨[],by simp,fun i hi => ⟨i,hi,rfl⟩⟩
      · obtain ⟨b,eq⟩ := IndependentTriple.swap_side A K T tr free d reg many reach
        obtain ⟨u,ul,ac⟩ := raw [b]
        exact ⟨u,by simp at ul;have := fp b;omega,fun i hi => ⟨b.val i,eq ▸ mem_image_of_mem _ hi,ac i⟩⟩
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
    obtain ⟨z,zl,zt⟩ := smallEnd W wc 7 (SmallEdgeRoute.cross_seven T W tr eq3 nt nc) possible
    change z.length≤7*C+4*D+h.length at zl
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
  have crossU : U∈SmallEdgeRoute.cross T := inside edge.2
  have oneEdge : 1≤(W.powersetCard 2∩SmallEdgeRoute.cross T).card :=
    card_pos.mpr ⟨U,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨ok,card_pair edge.1⟩,crossU⟩⟩
  have few : ((SmallEdgeRoute.cross T)\W.powersetCard 2).card≤8 := by
    rw [card_sdiff];have h := SmallEdgeRoute.cross_bound T tr;omega
  obtain ⟨z,zl,zt⟩ := smallEnd W tw 8 few ⟨U,edge.2,ok⟩
  change z.length≤8*C+4*D+h.length at zl
  exact ⟨(v++[a])++z,by simp;omega,glue M e T W _ _ land zt⟩

#print axioms shorten
end ParamTripleEdge
