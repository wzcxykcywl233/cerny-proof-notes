import ConnectedClassCount
import PhysicalTripleEntry

/-! A disconnected regular edge orbit of degree at least two consists of two
triangles. At degree one it is a perfect matching. -/
namespace DisconnectedOrbit
open Finset SixReturnMotion EdgeOrbitSix RegularSixEdges WeightedBallGrowth OrbitPairClasses TripleMergeTools
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

theorem triangles (E : Family) (d : ℕ) (reg : ∀ x,(nb E x).card=d) (many : 2≤d)
    (disc : ¬ConnectedClassCount.Connected E) :
    d=2 ∧ ∀ W : Edge,W.card=3 → ∃ x∈W,∃ y∈W,Adj E x y := by
  classical
  unfold ConnectedClassCount.Connected at disc
  push Not at disc
  obtain ⟨T,inh,proper,none⟩ := disc
  have outside : Tᶜ.Nonempty := by by_contra! eq;apply proper;simpa using congrArg (fun Z : Edge => Zᶜ) eq
  have closed (i j : I) (e : Adj E i j) : i∈T ↔ j∈T := by
    constructor
    · intro hi;by_contra n;exact none i hi j n e
    · intro hj;by_contra n;exact none j hj i n (RegularSixEdges.symm.mp e)
  have own (S : Edge) (side : S=T ∨ S=Tᶜ) (i : I) (hi : i∈S) : insert i (nb E i)⊆S := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    have eq := closed i j ((mem_nb _ _ _).mp hj)
    rcases side with rfl|rfl
    · exact eq.mp hi
    · exact mem_compl.mpr (fun h => (mem_compl.mp hi) (eq.mpr h))
  have count (i : I) : (insert i (nb E i)).card=d+1 := by
    rw [card_insert_of_notMem (fun h => ((mem_nb _ _ _).mp h).1 rfl),reg]
  obtain ⟨a,ha⟩ := inh
  obtain ⟨b,hb⟩ := outside
  have l := card_le_card (own T (.inl rfl) a ha)
  have r := card_le_card (own Tᶜ (.inr rfl) b hb)
  rw [count] at l r
  have sum := card_add_card_compl T
  simp only [Fintype.card_fin] at sum
  have ds : d=2 := by omega
  refine ⟨ds,?_⟩
  have inside (S : Edge) (side : S=T ∨ S=Tᶜ) (i j : I) (hi : i∈S) (hj : j∈S) (ne : i≠j) : Adj E i j := by
    have sz : S.card=3 := by rcases side with rfl|rfl <;> omega
    have eq : insert i (nb E i)=S := eq_of_subset_of_card_le (own S side i hi) (by rw [sz,count,ds])
    have h := mem_insert.mp (show j∈insert i (nb E i) from eq ▸ hj)
    exact (mem_nb _ _ _).mp (h.resolve_left ne.symm)
  intro W wc
  have either : 1<(W∩T).card ∨ 1<(W∩Tᶜ).card := by
    have div : W∩T∪(W∩Tᶜ)=W := by ext x;simp;tauto
    have hd := card_union_le (W∩T) (W∩Tᶜ)
    rw [div,wc] at hd
    omega
  have get (S : Edge) (side : S=T ∨ S=Tᶜ) (large : 1<(W∩S).card) : ∃ x∈W,∃ y∈W,Adj E x y := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp large
    exact ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,inside S side x y (mem_inter.mp hx).2 (mem_inter.mp hy).2 ne⟩
  exact either.elim (get T (.inl rfl)) (get Tᶜ (.inr rfl))

theorem compress {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ b,cheap b → p b≤C) (fp : ∀ b,p b≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (reach : ∀ i j,∃ w : List A,(action A).evalFrom i w=j)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i)) (x y : I) (xy : x≠y) (hit : s x=s y)
    (disc : ¬ConnectedClassCount.Connected (orbitEdges A {x,y})) (T : Edge) (tc : T.card≤3) :
    ∃ z : List α,z.length ≤ max (Fintype.card Q-1+2*C+D) (5*C+3*D)+h.length ∧
      (T.image (fun i => M.evalFrom (e i) z)).card≤2 := by
  classical
  by_cases low : T.card≤2
  · exact ⟨[],by simp,card_image_le.trans low⟩
  have tr : T.card=3 := by omega
  let K : Edge := {x,y}
  let E := orbitEdges A K
  have ec := of_pair A K (card_pair xy)
  obtain ⟨d,pos,reg,ct⟩ := OrbitDegrees.positive A reach E ec
  have finish (W : Edge) (wc : W.card≤3) (U : Edge) (eu : U∈E) (inW : U⊆W) :
      ∃ z : List α,z.length≤(E.card-1)*C+(E.card/2)*D+h.length ∧
        (W.image (fun i => M.evalFrom (e i) z)).card≤2 := by
    obtain ⟨w,wl,motion⟩ := OrbitPairClasses.act A p cheap C D cp fp chain E ec U K eu (seed A K)
    have eq : pre A K w=U := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (fun i hi => (mem_pre _ _ _ _).mpr (motion i hi))
      exact le_of_eq ((size A K _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans ((member A E ec U eu).1.trans (card_pair xy).symm).symm)
    obtain ⟨u,ul,ap⟩ := raw w
    exact ⟨u++h,by simp;omega,on_edge M e A x y xy h s gate hit W wc w u ap (eq ▸ inW)⟩
  by_cases enough : 2≤d
  · obtain ⟨ds,all⟩ := triangles E d reg enough disc
    obtain ⟨i,ii,j,jj,adj⟩ := all T tr
    obtain ⟨z,wl,ach⟩ := finish T tc {i,j} adj.2 (by simp [insert_subset_iff,ii,jj])
    have eq : E.card=6 := by omega
    rw [eq] at wl
    exact ⟨z,by simp at wl;omega,ach⟩
  have de : d=1 := by omega
  have sz : E.card=3 := by omega
  by_cases haveEdge : ∃ U∈E,U⊆T
  · obtain ⟨U,eu,ut⟩ := haveEdge
    obtain ⟨z,wl,ach⟩ := finish T tc U eu ut
    rw [sz] at wl
    exact ⟨z,by simp at wl;omega,ach⟩
  have valid (U : Edge) (hu : U∈E) : U.card=2 := (member A E ec U hu).1
  have free := (indep_iff E valid T).mpr haveEdge
  obtain ⟨u,W,ul,wc,land,final⟩ := PhysicalTripleEntry.enter M hs a e c onto entry E d pos reg T tr free
  obtain small|⟨U,eu,uw⟩ := final
  · have ach := glue M e T W u [] land (card_image_le.trans small)
    exact ⟨u,by omega,by simpa using ach⟩
  · obtain ⟨z,wl,ach⟩ := finish W wc U eu uw
    rw [sz] at wl
    exact ⟨u++z,by simp at wl ⊢;omega,glue M e T W u z land ach⟩

#print axioms compress
end DisconnectedOrbit
