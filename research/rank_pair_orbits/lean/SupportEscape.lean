import HajnalEscape

/-! Once the non-loop support has more than twice the hole count,
the union of holes in maximum independent sets cannot be saturated. -/
namespace LongReturns.Window57
open Finset CommonCore
variable {I : Type} [Fintype I] [DecidableEq I]

def StrongPush (R : ℕ→I→I→Prop) :=
  ∀ m : ℕ,∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (g : I→I) (i : I), i∈U ∧ g i∉U ∧ Function.Injective g ∧
      ∀ a b,R m (g a) (g b) → R (m+1) a b

omit [DecidableEq I] in
theorem StrongPush.weak {R : ℕ→I→I→Prop} (s : StrongPush R) : PushLayer R := by
  intro m U pos proper
  obtain ⟨g,i,hi,out,inj,back⟩:=s m U pos proper
  exact ⟨g,i,hi,out,fun _ e => inj e,back⟩

noncomputable def touching (R : I→I→Prop) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ j,i≠j ∧ (R i j ∨ R j i))

theorem touch (R : I→I→Prop) (i : I) :
    i∈touching R ↔ ∃ j,i≠j ∧ (R i j ∨ R j i) := by
  classical
  simp [touching]

theorem growingSupport (R : ℕ→I→I→Prop)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : StrongPush R) (start : ∃ x y,x≠y ∧ R 0 x y) (m : ℕ) :
    min (m+2) (Fintype.card I)≤(touching (R m)).card := by
  obtain ⟨x,y,ne,edge⟩:=start
  have init (j : ℕ) : ({x,y}:Finset I)⊆touching (R j) := by
    intro i hi
    have ee:=more 0 j (by omega) x y edge
    rcases mem_insert.mp hi with rfl|h
    · exact (touch _ _).mpr ⟨y,ne,.inl ee⟩
    rw [mem_singleton.mp h]
    exact (touch _ _).mpr ⟨x,ne.symm,.inr ee⟩
  induction m with
  | zero =>
    have :=card_le_card (init 0)
    rw [card_pair ne] at this
    omega
  | succ m ih =>
    have sub : touching (R m)⊆touching (R (m+1)) := by
      intro i hi
      obtain ⟨j,neq,ok⟩:=(touch _ _).mp hi
      exact (touch _ _).mpr ⟨j,neq,ok.imp (more _ _ (by omega) _ _) (more _ _ (by omega) _ _)⟩
    by_cases full : touching (R m)=univ
    · have :=card_le_card sub
      rw [full,card_univ] at this
      omega
    have un : (touching (R m))ᶜ.Nonempty := by
      obtain ⟨i,_,h⟩:=not_subset.mp (show ¬univ⊆touching (R m) from
        fun f => full (Subset.antisymm (subset_univ _) f))
      exact ⟨i,mem_compl.mpr h⟩
    have proper : (touching (R m))ᶜ≠univ := by
      intro eq
      exact mem_compl.mp (show x∈(touching (R m))ᶜ from eq.symm ▸ mem_univ _)
        (init m (by simp))
    obtain ⟨g,i,hi,off,inj,push⟩:=shift m _ un proper
    have gi : g i∈touching (R m) := by simpa using off
    obtain ⟨j,neq,ok⟩:=(touch _ _).mp gi
    obtain ⟨k,rfl⟩:=Finite.surjective_of_injective inj j
    have yes : i∈touching (R (m+1)):=(touch _ _).mpr
      ⟨k,fun eq => neq (congrArg g eq),ok.imp (push i k) (push k i)⟩
    have lt:=card_lt_card (show touching (R m)⊂touching (R (m+1)) from
      ⟨sub,fun back => mem_compl.mp hi (back yes)⟩)
    omega

omit [Fintype I] [DecidableEq I] in
private theorem restrictHard {R : ℕ→I→I→Prop}
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    {X : Finset I} {m n : ℕ} (le : m≤n) (hard : Independent (R n) X) :
    Independent (R m) X :=
  fun i hi j hj ne h => hard i hi j hj ne (more m n le i j h)

omit [Fintype I] in
private theorem moveHard {R : ℕ→I→I→Prop}
    (refl : ∀ m i,R m i i) {m : ℕ} {g : I→I}
    (push : ∀ a b,R m (g a) (g b) → R (m+1) a b)
    {X : Finset I} (hard : Independent (R (m+1)) X) :
    (X.image g).card=X.card ∧ Independent (R m) (X.image g) := by
  constructor
  · apply card_image_iff.mpr
    intro i hi j hj eq
    by_contra ne
    exact hard i hi j hj ne (push i j (by rw [eq];exact refl _ _))
  intro x hx y hy ne h
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
  exact hard i hi j hj (fun eq => ne (congrArg g eq)) (push _ _ h)

set_option maxHeartbeats 1400000 in
theorem supportStep (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : PushLayer R)
    (m h : ℕ) (pos : 0<h) (small : 2*h<Fintype.card I)
    (growth : 2*h<(touching (R m)).card)
    (cap : ∀ X : Finset I,Independent (R m) X → X.card+h≤Fintype.card I) :
    ∀ X : Finset I,Independent (R (m+h)) X → X.card+(h+1)≤Fintype.card I := by
  classical
  intro X hard
  by_contra! large
  have up:=cap X (restrictHard more (by omega) hard)
  have xc : X.card=Fintype.card I-h:=by omega
  let F (j : ℕ):=univ.filter (fun Y : Finset I =>
    Y.card=X.card ∧ Independent (R (m+j)) Y)
  have incl {i j : ℕ} (ij : i≤j) : F j⊆F i := by
    intro Y hy
    obtain ⟨ok,cc,ind⟩:=mem_filter.mp hy
    exact mem_filter.mpr ⟨ok,cc,restrictHard more (by omega) ind⟩
  have xmem : X∈F h := mem_filter.mpr ⟨mem_univ _,rfl,hard⟩
  let holes (j : ℕ) := univ.filter (fun i => ∃ Y∈F j,i∉Y)
  have hiff (i : I) (j : ℕ) : i∈holes j ↔ ∃ Y∈F j,i∉Y := by simp [holes]
  have bottom : h≤(holes h).card := by
    have sub : Xᶜ⊆holes h := fun i hi => (hiff _ _).mpr ⟨X,xmem,mem_compl.mp hi⟩
    have b:=card_le_card sub
    rw [card_compl] at b
    omega
  obtain ⟨C,U,all,anyMember,bound⟩:=hajnal (R m) X.card
    (fun Y hy => by have :=cap Y hy;omega)
    (F 0) ⟨X,incl (by omega) xmem⟩ (fun Y hy => (mem_filter.mp hy).2)
  have top : (holes 0).card<2*h := by
    have sub : holes 0⊆Cᶜ := by
      intro i hi
      obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
      exact mem_compl.mpr (fun inside => off ((all i).mp inside Y mem))
    have b:=card_le_card sub
    rw [card_compl] at b
    have := U.card_le_univ
    by_contra! bad
    have full : U=univ:=eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega)
    have low : touching (R m)⊆Cᶜ := by
      intro i hi
      obtain ⟨j,ne,ok⟩:=(touch _ _).mp hi
      obtain ⟨Y,yf,yj⟩:=(anyMember j).mp (by rw [full];exact mem_univ _)
      apply mem_compl.mpr
      intro ci
      have yi:=(all i).mp ci Y yf
      have yh : Independent (R m) Y:=(mem_filter.mp yf).2.2
      exact ok.elim (yh _ yi _ yj ne) (yh _ yj _ yi ne.symm)
    have :=card_le_card low
    rw [card_compl] at this
    omega
  have step (j : ℕ) (jl : j<h) : (holes (j+1)).card<(holes j).card := by
    have pos' : (holes (j+1)).Nonempty := by
      have sub : holes h⊆holes (j+1) := by
        intro i hi
        obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
        exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
      exact (card_pos.mp (by omega : 0<(holes h).card)).mono sub
    have proper : holes (j+1)≠univ := by
      have sub : holes (j+1)⊆holes 0 := by
        intro i hi
        obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
        exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
      intro eq
      have b:=card_le_card sub
      rw [eq,card_univ] at b
      omega
    obtain ⟨g,i,hi,out,uniq,push⟩:=shift (m+j) (holes (j+1)) pos' proper
    apply card_lt_card
    constructor
    · intro t ht
      obtain ⟨Y,mem,off⟩:=(hiff _ _).mp ht
      exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
    intro back
    obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
    obtain ⟨_,yc,yh⟩:=mem_filter.mp mem
    rw [←Nat.add_assoc] at yh
    obtain ⟨eq,ind⟩:=moveHard refl push yh
    apply out
    apply back
    apply (hiff _ _).mpr
    refine ⟨Y.image g,mem_filter.mpr ⟨mem_univ _,eq.trans yc,ind⟩,?_⟩
    intro bad
    obtain ⟨z,hz,e⟩:=mem_image.mp bad
    exact off (uniq z e ▸ hz)
  have count (j : ℕ) (jl : j≤h) : (holes j).card+j<2*h := by
    induction j with
    | zero => simpa using top
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega)
      omega
  have :=count h le_rfl
  omega


def shortLayers (h : ℕ) := h*(h+1)/2+min h 2

theorem strongEscape (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : StrongPush R)
    (start : ∃ x y,x≠y ∧ R 0 x y)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    ∀ X : Finset I,Independent (R (shortLayers h)) X → X.card+h<Fintype.card I := by
  induction h with
  | zero => exact hajnalEscape R refl more shift.weak start 0 small
  | succ h ih =>
    by_cases few : h<2
    · interval_cases h
      · exact hajnalEscape R refl more shift.weak start 1 small
      exact hajnalEscape R refl more shift.weak start 2 small
    have prev:=ih (by omega)
    have rec' : shortLayers (h+1)=shortLayers h+(h+1) := by
      unfold shortLayers
      rw [show (h+1)*(h+1+1)=h*(h+1)+2*(h+1) by ring]
      omega
    have big : 2*h+1≤ shortLayers h := by
      have b : 4*h≤h*(h+1)+2 := by nlinarith
      unfold shortLayers
      omega
    have growth:=growingSupport R more shift start (shortLayers h)
    rw [rec']
    intro X hard
    have :=supportStep R refl more shift.weak (shortLayers h) (h+1)
      (by omega) small (by omega) (fun Y hy => by have :=prev Y hy;omega) X hard
    omega

#print axioms strongEscape
end LongReturns.Window57
