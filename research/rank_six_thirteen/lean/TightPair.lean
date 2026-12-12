import ThirteenFrontier
/-! A stubborn two-point block forces fast compression on triples. -/
namespace LongReturns.TightPair
open Finset SixReturnMotion EdgeOrbitSix WeightedBallGrowth
variable {A : Set Perm} (p : A → ℕ) (F : Edge)

def Hard (b : ℕ) (T : Edge) : Prop :=
  ∀ w : List A, cost p w ≤ b → ¬ pre A F w ⊆ T

theorem left {B b : ℕ} {T : Edge} (hard : Hard p F B T) (g : A) (le : p g + b ≤ B) :
    Hard p F b (push g.val T) := by
  intro w wl sub
  apply hard (g::w) (by simp only [cost_cons];omega)
  rw [pre_cons]
  intro i hi
  have h : g.val i ∈ pre A F w := by simpa [back,mem_push] using hi
  simpa using (mem_push _ _ _).mp (sub h)

theorem avoid_iff (w : List A) :
    Disjoint (F.image (fun i => (action A).evalFrom i w)) F ↔ Disjoint F (pre A F w) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h i hi mem
    exact h (mem_image_of_mem _ hi) ((mem_pre _ _ _ _).mp mem)
  · intro h i hi mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h hj ((mem_pre _ _ _ _).mpr mem)

def Stuck : Prop :=
  ∀ w : List A, cost p w ≤ 14 → ¬ Disjoint (F.image (fun i => (action A).evalFrom i w)) F

theorem opposite (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4)
    {R S : Edge} (r : Hard p F 14 R) (s : Hard p F 14 S)
    (rc : R.card=3) (sc : S.card=3) (cover : F ⊆ R ∪ S) : S=Rᶜ := by
  have dis : Disjoint R S := by
    by_contra fail
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp fail
    have cf : Fᶜ.card=4 := by rw [card_compl,Fintype.card_fin,sizeF]
    have prop : Fᶜ≠univ := by intro eq;rw [eq,card_univ,Fintype.card_fin] at cf;omega
    obtain ⟨w,wl,hit⟩ : ∃ w : List A,cost p w≤14 ∧ i∈pre A F w := by
      by_contra! bad
      have b:=grow {i} Fᶜ (by simp) prop (by
        intro z hz u ul
        have iz : z=i := mem_singleton.mp hz
        exact mem_compl.mpr (fun h => bad u ul ((mem_pre _ _ _ _).mpr (iz ▸ h))))
      rw [card_singleton,cf] at b
      omega
    obtain ⟨j,hjF,hj'⟩ := not_disjoint_iff.mp (fun h => stuck w wl ((avoid_iff F w).mpr h))
    by_cases eq : i=j
    · have mem : i∈F := eq.symm ▸ hjF
      have non : ¬ F⊆R := by simpa using r [] (by simp)
      have non' : ¬ F⊆S := by simpa using s [] (by simp)
      obtain ⟨x,y,_,f⟩ := card_eq_two.mp sizeF
      rw [f] at mem cover non non'
      simp only [mem_insert,mem_singleton,insert_subset_iff,singleton_subset_iff,mem_union] at mem cover non non'
      rcases mem with rfl | rfl <;> tauto
    have pair : pre A F w = {i,j} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hit,hj'])
      rw [card_pair eq,EdgeOrbitSix.size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩),sizeF]
    rcases mem_union.mp (cover hjF) with h|h
    · exact r w wl (by rw [pair];simp [insert_subset_iff,hi,h])
    · exact s w wl (by rw [pair];simp [insert_subset_iff,hj,h])
  exact eq_of_subset_of_card_le (fun _ h => mem_compl.mpr (disjoint_right.mp dis h))
    (by rw [card_compl,Fintype.card_fin,sc,rc])

theorem weaker {T : Edge} {B b : ℕ} (h : Hard p F B T) (le : b≤B) :
    Hard p F b T := fun w wl => h w (wl.trans le)

theorem push_compl (g : Perm) (U : Edge) : push g Uᶜ = (push g U)ᶜ := by
  ext
  simp only [mem_push,mem_compl]

theorem divides (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4) {U : Edge}
    (uc : U.card=3) (u : Hard p F 19 U) (v : Hard p F 19 Uᶜ)
    (g : A) (gl : p g ≤ 5) : push g.val U=U ∨ push g.val U=Uᶜ := by
  have vc : Uᶜ.card=3 := by rw [card_compl,Fintype.card_fin,uc]
  let V := push g.val U
  have vh : Hard p F 14 V := left p F u g (by omega)
  have cv : Hard p F 14 Vᶜ := by rw [show Vᶜ=push g.val Uᶜ from (push_compl _ _).symm];exact left p F v g (by omega)
  have pick (X : Edge) (h : Hard p F 14 X) : ¬ F ⊆ X := by simpa using h [] (by simp)
  have a := pick U (weaker _ _ u (by decide))
  have b := pick Uᶜ (weaker _ _ v (by decide))
  have c := pick Vᶜ cv
  have split : F ⊆ U ∪ V ∨ F ⊆ Uᶜ ∪ V := by
    obtain ⟨x,y,_,f⟩ := card_eq_two.mp sizeF
    rw [f] at a b c ⊢
    simp only [insert_subset_iff,singleton_subset_iff,mem_union,mem_compl] at a b c ⊢
    tauto
  have sz : V.card=3 := (push_card _ _).trans uc
  rcases split with h|h
  · exact Or.inr (opposite p F sizeF stuck grow (weaker _ _ u (by decide)) vh uc sz h)
  · exact Or.inl (by simpa using opposite p F sizeF stuck grow (weaker _ _ v (by decide)) vh vc sz h)


variable (cheap : A → Prop)
def Chain : Prop :=
  ∀ X Y : Edge, X.Nonempty → X ⊂ Y → Y ≠ univ →
    Stable (action A) cheap X → Stable (action A) cheap Y → False

theorem touch (sizeF : F.card=2) (stuck : Stuck p F)
    (grow : Growth (action A) p 14 4)
    (reach : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
    (cp : ∀ g, cheap g → p g≤3) (fp : ∀ g,p g≤5)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    {T : Edge} (tc : T.card=3) (hard : Hard p F 25 T) (meet : ¬Disjoint T F) : False := by
  classical
  have proper : F≠univ := by intro e;rw [e,card_univ,Fintype.card_fin] at sizeF;omega
  obtain ⟨a,at',af⟩ := not_disjoint_iff.mp meet
  obtain ⟨g,cg,ga⟩ : ∃ g : A,cheap g ∧ g.val a ≠ a := by
    by_contra! fixed
    refine chain {a} F (by simp) ⟨singleton_subset_iff.mpr af,?_⟩ proper ?_ stable
    swap
    · intro i hi b hb
      rw [mem_singleton.mp hi]
      exact mem_singleton.mpr (fixed b hb)
    · intro sub
      have h := card_le_card (show F⊆{a} from sub)
      rw [sizeF,card_singleton] at h
      omega
  have ag : F={a,g.val a} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,af,show g.val a∈F from stable a af g cg])
    rw [card_pair (Ne.symm ga),sizeF]
  have swap : g.val (g.val a)=a := by
    have h : g.val (g.val a)∈F := stable _ (stable a af g cg) g cg
    rw [ag,mem_insert,mem_singleton] at h
    exact h.resolve_right (fun e => ga (g.val.injective e))
  have sat : Hard p F 19 (push g.val T) := left p F hard g (by have := cp g cg;omega)
  have eqT : push g.val T=Tᶜ := by
    apply opposite p F sizeF stuck grow (weaker _ _ hard (by decide)) (weaker _ _ sat (by decide))
      tc ((push_card _ _).trans tc)
    rw [ag]
    exact insert_subset (mem_union_left _ at') (singleton_subset_iff.mpr
      (mem_union_right _ (mem_image_of_mem g.val at')))
  rw [eqT] at sat
  have separates (b : A) (i j : I) :
      (b.val i∈T ↔ b.val j∈T) ↔ (i∈T ↔ j∈T) := by
    have act (z : I) : b.val z∈push b.val T ↔ z∈T := by simp [mem_push]
    have h:=act i
    have h':=act j
    rcases divides p F sizeF stuck grow tc (weaker _ _ hard (by decide)) sat b (fp _) with eq | eq
    · rw [eq] at h h'
      rw [h,h']
    · rw [eq,mem_compl] at h h'
      tauto
  have split (i j : I) (hi : i∈F) (hj : j∈F) (e : i∈T ↔ j∈T) : i=j := by
    have h : g.val a∉T := mem_compl.mp (eqT ▸ (show g.val a∈push g.val T from mem_image_of_mem g.val at'))
    rw [ag,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto
  obtain ⟨x,xf,z,out⟩:=full_can_leave (action A) reach F (card_pos.mp (by omega)) proper
  change z.val x ∉ F at out
  obtain ⟨y,xy,f⟩ : ∃ y,x≠y ∧ F={x,y} := by
    have h:=xf
    rw [ag,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,Ne.symm ga,ag⟩
    · exact ⟨_,ga,by rw [Finset.pair_comm];exact ag⟩
  have yf : y∈F := by rw [f];simp
  have zy : z.val y∈F := by
    obtain ⟨r,hr,rf⟩:=not_disjoint_iff.mp (stuck [z] (by simpa using (fp z).trans (show 5≤14 by decide)))
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
    change z.val i ∈F at rf
    rw [f,mem_insert,mem_singleton] at hi
    rw [hi.resolve_left (fun e => out (e ▸ rf))] at rf
    exact rf
  have reflect (i : I) (h : g.val i∈F) : i∈F := by
    rw [ag,mem_insert,mem_singleton] at h ⊢
    exact h.elim (fun e => Or.inr (g.val.injective (e.trans swap.symm))) (fun e => Or.inl (g.val.injective e))
  obtain ⟨w,wl,hit,esc,sep⟩ : ∃ w : List A,cost p w ≤ 3 ∧
      (action A).evalFrom (z.val y) w=x ∧ (action A).evalFrom (z.val x) w ∉ F ∧
      (((action A).evalFrom (z.val x) w∈T ↔ (action A).evalFrom (z.val y) w∈T) ↔
        (z.val x∈T ↔ z.val y∈T)) := by
    by_cases e : z.val y=x
    · exact ⟨[],by simp,e,out,Iff.rfl⟩
    have h : g.val (z.val y)=x := by
      rw [ag,mem_insert,mem_singleton] at zy xf
      rcases xf with e1|e1 <;> rcases zy with e2|e2 <;> rw [e1,e2] at e ⊢ <;> first | exact swap | rfl | contradiction
    exact ⟨[g],by simpa using cp g cg,h,fun r => out (reflect _ r),separates g _ _⟩
  let t := (action A).evalFrom (z.val x) w
  have diff : ¬(t∈T ↔ x∈T) := by
    rw [hit,separates] at sep
    exact fun h => xy (split _ _ xf yf (sep.mp h))
  have along : t∈T ↔ y∈T := by
    have other : ¬(x∈T ↔ y∈T) := fun h => xy (split _ _ xf yf h)
    tauto
  have endt : z.val t ∉ F := fun h =>
    esc (show t∈F from (z.val.injective (split _ _ h zy ((separates z t y).mpr along))).symm ▸ yf)
  apply stuck (z::(w++[z])) (by simp only [cost_cons,cost_append,cost_nil];have := fp z;omega)
  apply disjoint_left.mpr
  intro r hr rf
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
  rw [DFA.evalFrom_cons,DFA.evalFrom_of_append] at rf
  change z.val ((action A).evalFrom (z.val i) w)∈F at rf
  rw [f,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact endt rf
  · rw [hit] at rf;exact out rf


theorem outside (sizeF : F.card=2)
    (cp : ∀ g,cheap g → p g≤3)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    {T : Edge} (tc : T.card=3) (dis : Disjoint T F)
    (one : ∃ w : List A,cost p w ≤ 19 ∧ Disjoint (F.image (fun i => (action A).evalFrom i w)) F) :
    ∃ w : List A,cost p w ≤ 25 ∧ pre A F w ⊆ T := by
  classical
  obtain ⟨w,wl,d⟩ := one
  let E := pre A F w
  have ef : Disjoint F E := (avoid_iff F w).mp d
  have ec : E.card=2 := (EdgeOrbitSix.size _ _ _ ((mem_orb _ _ _).mpr ⟨w,rfl⟩)).trans sizeF
  have tf : F ⊆ Tᶜ := fun _ h => mem_compl.mpr (disjoint_right.mp dis h)
  have tc' : Tᶜ.card=3 := by rw [card_compl,Fintype.card_fin,tc]
  obtain ⟨i,hi,hf⟩ : ∃ i,i∈Tᶜ ∧ i∉F := by
    by_contra! sub
    have l := card_le_card (show Tᶜ⊆F from sub)
    omega
  have desc : Tᶜ=insert i F := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hi tf) (by rw [card_insert_of_notMem hf];omega)
  have step (U : Edge) (uc : U.card≤2) (ne : U.Nonempty) (df : Disjoint F U) :
      ∃ j∈U,∃ b : A,cheap b ∧ b.val j∉U := by
    by_contra! keep
    have tot : (F∪U).card=F.card+U.card := card_union_of_disjoint df
    have lt : F ⊂ F∪U := by
      refine ⟨subset_union_left,?_⟩
      obtain ⟨y,hy⟩:=ne
      exact fun sub => disjoint_right.mp df hy (sub (mem_union_right _ hy))
    apply chain F _ (card_pos.mp (by omega)) lt (by
      intro eq;rw [eq,card_univ,Fintype.card_fin] at tot;omega) stable
    intro j hj b hb
    rcases mem_union.mp hj with h|h
    · exact mem_union_left _ (stable j h b hb)
    · exact mem_union_right _ (keep j h b hb)
  have exit : ∃ v : List A, cost p v ≤ 6 ∧ (action A).evalFrom i v ∉ E ∧
      ∀ x∈F,(action A).evalFrom x v ∈ F := by
    by_cases ie : i∈E
    swap
    · exact ⟨[],by simp,ie,fun _ h => h⟩
    obtain ⟨j,hj,b,cb,out⟩ := step {i} (by simp) (by simp)
      (disjoint_right.mpr (by simpa using hf))
    rw [mem_singleton.mp hj,mem_singleton] at out
    by_cases bi : b.val i∈E
    swap
    · exact ⟨[b],by simpa using (cp b cb).trans (show 3≤6 by decide),bi,fun x h => stable x h b cb⟩
    have eq : E={b.val i,i} := by
      symm
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff,bi,ie]) (by rw [ec,card_pair out])
    obtain ⟨j,hj,c,cc,out'⟩ := step E ec.le ⟨_,ie⟩ ef
    rw [eq,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ⟨[b,c],by simp only [cost_cons,cost_nil];have:=cp b cb;have:=cp c cc;omega,
        out',fun x h => stable _ (stable x h b cb) c cc⟩
    · exact ⟨[c],by simpa using (cp c cc).trans (show 3≤6 by decide),out',fun x h => stable x h c cc⟩
  obtain ⟨u,ul,esc,keep⟩:=exit
  refine ⟨u++w,by rw [cost_append];omega,?_⟩
  intro j hj
  have h : (action A).evalFrom j u ∈ E := (mem_pre _ _ _ _).mpr (by
    rw [←DFA.evalFrom_of_append]
    exact (mem_pre _ _ _ _).mp hj)
  by_contra miss
  have bad : j∈Tᶜ := mem_compl.mpr miss
  rw [desc,mem_insert] at bad
  exact bad.elim (fun e => esc (e ▸ h)) (fun f => disjoint_left.mp ef (keep _ f) h)

theorem triples (sizeF : F.card=2) (stuck : Stuck p F)
    (reach : ∀ i j,∃ u : List A,(action A).evalFrom i u=j)
    (cp : ∀ g, cheap g → p g≤3) (fp : ∀ g,p g≤5)
    (chain : Chain cheap) (stable : Stable (action A) cheap F)
    (T : Edge) (tc : T.card=3) : ∃ w : List A,cost p w ≤ 25 ∧ pre A F w ⊆ T := by
  have grow := WeightedBallGrowth.grow (action A) p cheap 3 5 (by decide) cp fp reach chain
  by_cases d : Disjoint T F
  · exact outside p F cheap sizeF cp chain stable tc d
      (WeightedHoleEscape.moves p 8 11 (grow 1) (grow 2) F F sizeF sizeF)
  by_contra! hard
  exact touch p F cheap sizeF stuck (grow 3) reach cp fp chain stable tc hard d

#print axioms triples
end LongReturns.TightPair

