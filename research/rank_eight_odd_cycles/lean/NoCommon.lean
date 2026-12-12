import GenericWeighted

/-! When the target edge contains no nonempty cheap orbit, its cheap
preimages alone suffice for the disjoint-edge argument. -/
namespace LongReturns.GenericHoles
open Finset WeightedBallGrowth
variable {γ I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem freeEscape (D : DFA γ I) (p : γ→ℕ) (cheap : γ→Prop)
    (L : ℕ) (cp : ∀ b,cheap b → p b≤L)
    (F : Finset I) (forbid : F.card=2)
    (free : ∀ X : Finset I,X.Nonempty → X⊆F → Stable D cheap X → False)
    (i : I) : ∃ w : List γ,cost p w≤2*L ∧ D.evalFrom i w∉F := by
  by_contra! trap
  have here : i∈F:=trap [] (by simp)
  have ex : ∃ a,cheap a ∧ D.step i a≠i:=by
    by_contra! fixed
    refine free {i} (by simp) (singleton_subset_iff.mpr here) ?_
    intro x hx a ha
    rw [mem_singleton.mp hx,fixed a ha]
    simp
  obtain ⟨a,ca,diff⟩:=ex
  have there : D.step i a∈F:=trap [a] (by simp;have:=cp _ ca;omega)
  have pair : F={D.step i a,i} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,here,there])
    rw [card_pair diff,forbid]
  apply free F ⟨i,here⟩ le_rfl
  intro x hx b cb
  have := cp b cb
  rw [pair] at hx
  rcases mem_insert.mp hx with rfl|eq
  · exact trap [a,b] (by simp;have:=cp _ ca;omega)
  · rw [mem_singleton.mp eq]
    exact trap [b] (by simp;omega)

theorem noCommon (D : DFA γ I) (perm : ∀ a,Function.Injective (fun i => D.step i a))
    (nI : 5≤Fintype.card I) (p : γ→ℕ) (cheap : γ→Prop)
    (L K : ℕ) (lk : L≤K) (cp : ∀ b,cheap b → p b≤L) (fp : ∀ b,p b≤K)
    (reach : ∀ i j, ∃ w : List γ, D.evalFrom i w=j)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
        Stable D cheap X → Stable D cheap Y → False)
    (H F : Finset I) (holes : H.card=2) (forbid : F.card=2)
    (free : ∀ X : Finset I,X.Nonempty → X⊆F → Stable D cheap X → False) :
    ∃ w : List γ,cost p w≤K+4*L ∧ Disjoint (H.image (fun i => D.evalFrom i w)) F := by
  classical
  by_contra! blocked
  have grows:=grow D p cheap L K lk cp fp reach chain
  let A (w : List γ) := H.image (fun i => D.evalFrom i w)
  let B (E : Finset I) := ∃ v : List γ,cost p v≤2*L ∧ pre D F v=E
  have cross (u : List γ) (ul : cost p u≤K+2*L) (E : Finset I) (hE : B E) : ¬Disjoint (A u) E:=by
    obtain ⟨v,vl,rfl⟩:=hE
    obtain ⟨z,hz,zz⟩:=not_disjoint_iff.mp (blocked (u++v) (by rw [cost_append];omega))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [DFA.evalFrom_of_append] at zz
    exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ hi,(mem_pre _ _ _ _).mpr zz⟩
  have ac (w : List γ) : (A w).card=2:=by
    obtain ⟨q,hq⟩:=eval_perm D perm w
    simp only [A,hq,card_image_of_injective _ q.injective,holes]
  have bc (E : Finset I) (h : B E) : E.card=2:=by
    obtain ⟨v,_,rfl⟩:=h
    rw [pre_card D perm,forbid]
  have none (i : I) : ∃ E,B E ∧ i∉E:=by
    obtain ⟨w,wl,out⟩:=freeEscape D p cheap L cp F forbid free i
    exact ⟨_,⟨w,wl,rfl⟩,fun mem => out ((mem_pre _ _ _ _).mp mem)⟩
  have impossible (C : Finset I) (small : C.card≤4)
      (sub : ∀ w : List γ,cost p w≤K+2*L → A w⊆C) : False:=by
    have proper : C≠univ:=by intro eq;rw [eq,card_univ] at small;omega
    have b:=grows 2 H C (card_pos.mp (by omega)) proper
      (fun x hx w wl => sub w wl (mem_image_of_mem _ hx))
    omega
  have wide (C : Finset I) (cc : C.card≤3) (sub : ∀ E,B E → E⊆C) : False:=by
    apply impossible C (by omega)
    intro u ul x hx
    obtain ⟨y,hy⟩:=card_eq_one.mp (show ((A u).erase x).card=1 by rw [card_erase_of_mem hx,ac])
    obtain ⟨E,hE,ny⟩:=none y
    obtain ⟨z,hz,ze⟩:=not_disjoint_iff.mp (cross u ul E hE)
    by_cases eq : z=x
    · exact eq ▸ sub E hE ze
    have zy : z=y := mem_singleton.mp (show z∈({y}:Finset I) from hy ▸ mem_erase.mpr ⟨eq,hz⟩)
    exact (ny (zy ▸ ze)).elim
  obtain ⟨E,G,hE,hG,dc⟩:=apart B bc ⟨_,[],by simp,rfl⟩ none wide
  apply impossible (E∪G) (by rw [card_union_of_disjoint dc,bc _ hE,bc _ hG])
  exact fun u ul => cover (ac u) dc (cross u ul E hE) (cross u ul G hG)

#print axioms freeEscape
#print axioms noCommon
end LongReturns.GenericHoles
