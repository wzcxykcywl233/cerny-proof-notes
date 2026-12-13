import Hajnal

/-! A directed escape bound for any number of holes strictly below
half the labels. At each layer, the maximum independent sets have
a common core by Hajnal's inequality. Each short shift pushes at
least one additional hole into their union of omitted labels. -/
namespace LongReturns.Window57
open Finset CommonCore
variable {I : Type} [Fintype I] [DecidableEq I]

def layers (h : ℕ) := h*(h+3)/2

theorem layers_succ (h : ℕ) : layers (h+1)=layers h+(h+2) := by
  unfold layers
  rw [show (h+1)*(h+1+3)=h*(h+3)+2*(h+2) by ring]
  omega

/-- A shift may be singular. It must have an escaping point with
a singleton fibre. Edges in the lower graph pull back one layer. -/
def PushLayer (R : ℕ→I→I→Prop) :=
  ∀ m : ℕ,∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (g : I→I) (i : I), i∈U ∧ g i∉U ∧ (∀ j,g j=g i → j=i) ∧
      ∀ a b,R m (g a) (g b) → R (m+1) a b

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
theorem hajnalStep (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : PushLayer R)
    (m h : ℕ) (pos : 0<h) (small : 2*h<Fintype.card I)
    (cap : ∀ X : Finset I,Independent (R m) X → X.card+h≤Fintype.card I) :
    ∀ X : Finset I,Independent (R (m+(h+1))) X → X.card+(h+1)≤Fintype.card I := by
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
  have xmem : X∈F (h+1) := mem_filter.mpr ⟨mem_univ _,rfl,hard⟩
  let holes (j : ℕ) := univ.filter (fun i => ∃ Y∈F j,i∉Y)
  have hiff (i : I) (j : ℕ) : i∈holes j ↔ ∃ Y∈F j,i∉Y := by simp [holes]
  have bottom : h≤(holes (h+1)).card := by
    have sub : Xᶜ⊆holes (h+1) := fun i hi => (hiff _ _).mpr ⟨X,xmem,mem_compl.mp hi⟩
    have b:=card_le_card sub
    rw [card_compl] at b
    omega
  obtain ⟨C,U,all,_,bound⟩:=hajnal (R m) X.card
    (fun Y hy => by have :=cap Y hy;omega)
    (F 0) ⟨X,incl (by omega) xmem⟩ (fun Y hy => (mem_filter.mp hy).2)
  have top : (holes 0).card≤2*h := by
    have sub : holes 0⊆Cᶜ := by
      intro i hi
      obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
      exact mem_compl.mpr (fun inside => off ((all i).mp inside Y mem))
    have b:=card_le_card sub
    rw [card_compl] at b
    have := U.card_le_univ
    omega
  have step (j : ℕ) (jl : j≤h) : (holes (j+1)).card<(holes j).card := by
    have pos' : (holes (j+1)).Nonempty := by
      have sub : holes (h+1)⊆holes (j+1) := by
        intro i hi
        obtain ⟨Y,mem,off⟩:=(hiff _ _).mp hi
        exact (hiff _ _).mpr ⟨Y,incl (by omega) mem,off⟩
      exact (card_pos.mp (by omega : 0<(holes (h+1)).card)).mono sub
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
  have count (j : ℕ) (jl : j≤h+1) : (holes j).card+j≤2*h := by
    induction j with
    | zero => simpa using top
    | succ j ih =>
      have := ih (by omega)
      have := step j (by omega)
      omega
  have :=count (h+1) le_rfl
  omega

theorem hajnalEscape (R : ℕ→I→I→Prop)
    (refl : ∀ m i,R m i i)
    (more : ∀ m n : ℕ,m≤n → ∀ i j,R m i j → R n i j)
    (shift : PushLayer R)
    (start : ∃ x y,x≠y ∧ R 0 x y)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    ∀ X : Finset I,Independent (R (layers h)) X → X.card+h<Fintype.card I := by
  induction h with
  | zero =>
    intro X hard
    obtain ⟨x,y,ne,e⟩:=start
    have lt : X⊂univ := by
      refine ⟨subset_univ _,?_⟩
      intro full
      exact hard x (full (mem_univ _)) y (full (mem_univ _)) ne e
    simpa using card_lt_card lt
  | succ h ih =>
    have prev:=ih (by omega)
    rw [layers_succ]
    intro X hard
    have :=hajnalStep R refl more shift (layers h) (h+1) (by omega) small
      (fun Y hy => by have :=prev Y hy;omega) X hard
    omega

#print axioms hajnalStep
#print axioms hajnalEscape
end LongReturns.Window57
