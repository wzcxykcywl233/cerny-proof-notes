import AdaptiveSixRoute

/-! A kernel edge and all its permutation translates. An inverse menu step
corresponds to prepending the positive original return to a witness. -/
namespace EdgeOrbitSix
open Finset SixReturnMotion WeightedBallGrowth

abbrev Edge := Finset I
abbrev Family := Finset Edge

def push (p : Perm) (U : Edge) := U.image p
def back {A : Set Perm} (b : A) (U : Edge) : Edge := push b.val.symm U
noncomputable def pre (A : Set Perm) (K : Edge) (w : List A) : Edge := by
  classical
  exact univ.filter (fun i => (action A).evalFrom i w∈K)
noncomputable def orbitEdges (A : Set Perm) (K : Edge) : Family := by
  classical
  exact univ.filter (fun U => ∃ w : List A, pre A K w=U)

theorem mem_pre (A : Set Perm) (K : Edge) (w : List A) (i : I) :
    i∈pre A K w ↔ (action A).evalFrom i w∈K := by
  classical
  simp [pre]

theorem mem_push (p : Perm) (U : Edge) (i : I) : i∈push p U ↔ p.symm i∈U := by
  unfold push
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using hj
  · intro h;exact mem_image.mpr ⟨_,h,p.apply_symm_apply _⟩

theorem push_card (p : Perm) (U : Edge) : (push p U).card=U.card := card_image_of_injective _ p.injective
theorem back_inj {A : Set Perm} (b : A) : Function.Injective (back b) := by
  intro U V h
  ext i
  have key := Finset.ext_iff.mp h (b.val.symm i)
  simpa only [back,mem_push,Equiv.symm_symm,Equiv.apply_symm_apply] using key

@[simp] theorem pre_nil (A : Set Perm) (K : Edge) : pre A K []=K := by ext i;exact mem_pre A K [] i
theorem pre_cons (A : Set Perm) (K : Edge) (b : A) (w : List A) : pre A K (b::w)=back b (pre A K w) := by
  ext i
  rw [mem_pre,back,mem_push,mem_pre];rfl

theorem mem_orb (A : Set Perm) (K U : Edge) :
    U∈orbitEdges A K ↔ ∃ w : List A,pre A K w=U := by
  classical
  simp [orbitEdges]

theorem seed (A : Set Perm) (K : Edge) : K∈orbitEdges A K := (mem_orb _ _ _).mpr ⟨[],pre_nil _ _⟩

theorem size (A : Set Perm) (K U : Edge) (h : U∈orbitEdges A K) : U.card=K.card := by
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp h
  clear h
  induction w with
  | nil => rw [pre_nil]
  | cons b w ih => rw [pre_cons,back,push_card]; assumption

theorem back_mem (A : Set Perm) (K : Edge) (U : Edge) (b : A) (hu : U∈orbitEdges A K) :
    back b U∈orbitEdges A K := by
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hu
  exact (mem_orb _ _ _).mpr ⟨b::w,pre_cons _ _ _ _⟩

theorem back_iff {A : Set Perm} (K : Edge) (b : A) (U : Edge) : back b U∈orbitEdges A K ↔ U∈orbitEdges A K := by
  let E := orbitEdges A K
  have sub : E.image (back b)⊆E := image_subset_iff.mpr (fun u hu => back_mem _ _ _ b hu)
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (back_inj b)])
  constructor
  · intro h
    change back b U∈E at h
    rw [←eq] at h
    obtain ⟨V,hV,eq'⟩ := mem_image.mp h
    exact (back_inj b eq') ▸ hV
  · exact back_mem _ _ _ b

theorem can_leave (A : Set Perm) (K : Edge) (X : Family) (start : K∈X)
    (missing : ∃ U∈orbitEdges A K,U∉X) : ∃ U∈X,∃ b : A,back b U∉X := by
  classical
  by_contra! closed
  have stay (w : List A) : pre A K w∈X := by
    induction w with
    | nil => simpa using start
    | cons b w ih => rw [pre_cons];exact closed _ ih b
  obtain ⟨U,hU,out⟩ := missing
  obtain ⟨w,rfl⟩ := (mem_orb _ _ _).mp hU
  exact out (stay _)

def StableEdges {A : Set Perm} (cheap : A → Prop) (X : Family) := ∀ U∈X,∀ b,cheap b → back b U∈X

theorem reflect {A : Set Perm} (cheap : A → Prop) (X : Family) (st : StableEdges cheap X)
    (b : A) (bc : cheap b) (U : Edge) : back b U∈X ↔ U∈X := by
  have sub : X.image (back b)⊆X := image_subset_iff.mpr (fun u hu => st u hu b bc)
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (back_inj b)])
  constructor
  · intro h
    rw [←eq] at h
    obtain ⟨V,hV,same⟩ := mem_image.mp h
    exact (back_inj b same) ▸ hV
  · exact fun h => st U h b bc

theorem fixed_unique {A : Set Perm} (cheap : A → Prop)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action A) cheap X → Stable (action A) cheap Y → False)
    (U V : Edge) (uc : U.card=2) (vc : V.card=2)
    (fu : ∀ b,cheap b → back b U=U) (fv : ∀ b,cheap b → back b V=V) : U=V := by
  classical
  by_contra ne
  have st (X : Edge) (f : ∀ b,cheap b → back b X=X) : Stable (action A) cheap X := by
    intro i hi b bc
    have eq := Finset.ext_iff.mp (f b bc) i
    exact (by simpa [back,mem_push] using eq : b.val i∈X ↔ i∈X).mpr hi
  have sub : U⊂U∪V := by
    refine ssubset_of_subset_of_ne subset_union_left ?_
    intro eq
    have vu : V⊆U := eq ▸ subset_union_right
    exact ne (eq_of_subset_of_card_le vu (by omega)).symm
  have sm : U∪V≠univ := by
    intro eq
    have h := Finset.card_union_le U V
    rw [eq,card_univ,Fintype.card_fin] at h;omega
  exact chain U (U∪V) (card_pos.mp (by omega)) sub sm (st U fu) (by
    intro i hi b bc
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (st U fu i h b bc)
    · exact mem_union_right _ (st V fv i h b bc))

#print axioms fixed_unique
end EdgeOrbitSix
