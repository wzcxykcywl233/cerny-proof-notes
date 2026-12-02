import OrbitPairClasses
import DefectOneConnectivity

/-! Pay once for each disjoint unordered-pair orbit. A singular gate exits the
current orbit; all motion inside it is priced in the positive alphabet. -/
namespace OrbitGateSweep
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth
open OrbitPairClasses

theorem forward (A : Set Perm) (g : A) (U : Edge) :
    orbitEdges A (U.image g.val)=orbitEdges A U := by
  have undo : back g (U.image g.val)=U := by simp [back,push,image_image,Function.comp_def]
  apply same A U _
  apply (back_iff U g _).mp
  rw [undo]
  exact seed A U

theorem next (A : Set Perm) (s : I → I)
    (sync : ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w)
    (X : Finset Family) (missing : ∃ F∈classes A,F∉X) :
    ∃ U : Edge,U.card=2 ∧ orbitEdges A U∉X ∧ ((U.image s).card≤1 ∨ orbitEdges A (U.image s)∈X) := by
  classical
  let W := DefectOneConnectivity.withGate (action A) s
  by_contra! stuck
  have safe (w : List (Option A)) (U : Edge) (uc : U.card=2) (out : orbitEdges A U∉X) :
      (U.image (fun z => W.evalFrom z w)).card=2 := by
    induction w generalizing U with
    | nil => simpa using uc
    | cons b w ih =>
      let V := U.image (fun z => W.step z b)
      have eq : U.image (fun z => W.evalFrom z (b::w))=V.image (fun z => W.evalFrom z w) := by
        simp [V,DFA.evalFrom_cons,image_image,Function.comp_def]
      rw [eq]
      cases b with
      | none =>
        have no := stuck U uc out
        have few : (U.image s).card≤2 := card_image_le.trans uc.le
        exact ih _ (by change (U.image s).card=2;omega) no.2
      | some b =>
        have c : V.card=2 := (card_image_of_injective _ b.val.injective).trans uc
        exact ih _ c (by change orbitEdges A (U.image b.val)∉X;rw [forward];exact out)
  obtain ⟨F,hf,out⟩ := missing
  obtain ⟨U,hu⟩ := nonempty A F hf
  obtain ⟨uc,eq⟩ := member A F hf U hu
  obtain ⟨i,j,ne,huv⟩ := card_eq_two.mp uc
  obtain ⟨w,hit⟩ := sync i j
  have bad := safe w U uc (eq ▸ out)
  rw [huv] at bad
  change W.evalFrom i w=W.evalFrom j w at hit
  simpa [hit] using bad

def charge (C D H : ℕ) (F : Family) := (F.card-1)*C+(F.card/2)*D+H

theorem sweep {α Q : Type*} [DecidableEq Q] (M : DFA α Q) (e : I → Q)
    (A : Set Perm) (p : A → ℕ) (cheap : A → Prop) (C D : ℕ)
    (cp : ∀ b,cheap b → p b≤C) (fp : ∀ b,p b≤C+D)
    (chain : ∀ X Y : Edge,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (raw : ∀ w : List A,∃ u : List α,u.length≤cost p w ∧ ∀ i,M.evalFrom (e i) u=e ((action A).evalFrom i w))
    (h : List α) (s : I → I) (gate : ∀ i,M.evalFrom (e i) h=e (s i))
    (sync : ∀ i j,∃ w : List (Option A),
      (DefectOneConnectivity.withGate (action A) s).evalFrom i w=(DefectOneConnectivity.withGate (action A) s).evalFrom j w) :
    ∀ U : Edge,U.card=2 → ∃ w : List α,w.length≤∑ E∈classes A,charge C D h.length E ∧
      (U.image (fun i => M.evalFrom (e i) w)).card≤1 := by
  classical
  let costF := charge C D h.length
  let paid (F : Family) (n : ℕ) := ∀ U∈F,∃ w : List α,w.length≤n ∧ (U.image (fun i => M.evalFrom (e i) w)).card≤1
  have step (X : Finset Family) (old : ∀ F∈X,paid F (∑G∈X,costF G)) (V : Edge) (vc : V.card=2)
      (out : orbitEdges A V∉X) (link : (V.image s).card≤1 ∨ orbitEdges A (V.image s)∈X) :
      ∀ F∈insert (orbitEdges A V) X,paid F (∑G∈insert (orbitEdges A V) X,costF G) := by
    let E := orbitEdges A V
    let T := V.image s
    let B := ∑G∈X,costF G
    have endword : ∃ z : List α,z.length≤B ∧ (T.image (fun i => M.evalFrom (e i) z)).card≤1 := by
      rcases link with lo|good
      · exact ⟨[],by simp,card_image_le.trans lo⟩
      · exact old _ good T (seed _ _)
    obtain ⟨z,zl,last⟩ := endword
    intro F hF
    rw [sum_insert out]
    rcases mem_insert.mp hF with rfl|previous
    · intro U hu
      obtain ⟨w,wl,land⟩ := act A p cheap C D cp fp chain E (of_pair A V vc) U V hu (seed _ _)
      obtain ⟨u,ul,ac⟩ := raw w
      refine ⟨(u++h)++z,?_,?_⟩
      · simp only [List.length_append]
        change _≤(E.card-1)*C+(E.card/2)*D+h.length+B
        omega
      · apply (card_le_card (t:=T.image (fun i => M.evalFrom (e i) z)) _).trans last
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have hv := land i hi
        refine mem_image.mpr ⟨s ((action A).evalFrom i w),mem_image_of_mem _ hv,?_⟩
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,ac,gate]
    · intro U hu
      obtain ⟨w,wl,res⟩ := old F previous U hu
      exact ⟨w,by omega,res⟩
  have finish (fuel : ℕ) : ∀ X : Finset Family,X⊆classes A → (classes A).card-X.card≤fuel →
      (∀ F∈X,paid F (∑G∈X,costF G)) → ∀ F∈classes A,paid F (∑G∈classes A,costF G) := by
    induction fuel with
    | zero =>
      intro X sub fuel old
      have eq : X=classes A := eq_of_subset_of_card_le sub (by omega)
      exact eq ▸ old
    | succ fuel ih =>
      intro X sub bound old
      by_cases done : classes A⊆X
      · exact (le_antisymm sub done : X=classes A) ▸ old
      obtain ⟨V,vc,out,link⟩ := next A s sync X (by simpa only [Finset.not_subset] using done)
      apply ih (insert (orbitEdges A V) X) (insert_subset (of_pair A _ vc) sub)
      · rw [card_insert_of_notMem out];omega
      · exact step X old V vc out link
  have all := finish (classes A).card ∅ (empty_subset _) (by simp) (by simp)
  exact fun U uc => all _ (of_pair A U uc) U (seed _ _)

#print axioms sweep
end OrbitGateSweep
