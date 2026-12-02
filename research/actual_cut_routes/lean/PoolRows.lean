import CrossLayerWitness

/-! Subset-to-point navigation inside a single orbit. The row price is
measured throughout in the original alphabet. -/
namespace PoolRows
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

variable {I : Type*}

def Row {α Q : Type*} (M : DFA α Q) (e : I → Q) (f : I → I) (B : ℕ) : Prop :=
  ∃ w : List α,w.length≤B ∧ ∀ i,M.evalFrom (e i) w=e (f i)

theorem comp {α Q : Type*} {M : DFA α Q} {e : I → Q} {f g : I → I} {C D : ℕ}
    (r : Row M e f C) (s : Row M e g D) : Row M e (g ∘ f) (C+D) := by
  obtain ⟨v,vl,vh⟩ := r;obtain ⟨w,wl,wh⟩ := s
  exact ⟨v++w,by simp;omega,fun i => by rw [DFA.evalFrom_of_append,vh,wh];rfl⟩

def gen {α Q : Type*} (M : DFA α Q) (e : I → Q) (c : Q → I) (k : ℕ) : Set (Equiv.Perm I) :=
  {p | ∃ w : List α,w.length≤k ∧ ∀ i,c (M.evalFrom (e i) w)=p i}

def action (A : Set (Equiv.Perm I)) (start : I) : DFA A I where
  start := start
  step i p := p.val i
  accept := Set.univ

theorem positive [Fintype I] (A : Set (Equiv.Perm I)) (start : I) (g : Subgroup.closure A) :
    ∃ w : List A,∀ i,(action A start).evalFrom i w=g.val i := by
  have member : g.val∈Submonoid.closure A := by rw [←Subgroup.closure_toSubmonoid_of_finite];exact g.property
  generalize he : g.val=b at member ⊢
  clear he g
  induction member using Submonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a,ha⟩],fun _ => rfl⟩
  | one => exact ⟨[],fun _ => rfl⟩
  | mul a b _ _ ia ib =>
    obtain ⟨s,hs⟩ := ia;obtain ⟨t,ht⟩ := ib
    exact ⟨t++s,fun _ => by rw [DFA.evalFrom_of_append,ht,hs];rfl⟩

theorem realize {α Q : Type*} (M : DFA α Q) (e : I → Q) (A : Set (Equiv.Perm I)) (C : ℕ)
    (raw : ∀ g∈A,Row M e g C) (start : I) (w : List A) :
    ∃ p : Equiv.Perm I,(∀ i,(action A start).evalFrom i w=p i) ∧ Row M e p (w.length*C) := by
  induction w with
  | nil => exact ⟨1,fun _ => rfl,[],by simp,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨p,ap,rp⟩ := ih
    obtain ⟨v,vl,acts⟩ := comp (raw a.val a.property) rp
    exact ⟨a.val.trans p,fun i => ap (a.val i),v,by simp [Nat.succ_mul];omega,acts⟩

def Nav {α Q : Type*} [DecidableEq I] (M : DFA α Q) (e : I → Q) (O : Finset I) (A : ℕ) : Prop :=
  ∀ (X : Finset I),X.Nonempty → X⊆O → ∀ b∈O,∃ g : Equiv.Perm I,
    Row M e g ((O.card-X.card)*A) ∧ (∀ i,g i∈O ↔ i∈O) ∧ b∈X.image g

theorem in_orbit {α Q : Type*} [Fintype I] [DecidableEq I] (M : DFA α Q) (e : I → Q)
    (A : Set (Equiv.Perm I)) (C : ℕ) (raw : ∀ g∈A,Row M e g C) (O : Finset I)
    (keep : ∀ g∈A,∀ i,g i∈O ↔ i∈O)
    (reach : ∀ i∈O,∀ j∈O,j∈MulAction.orbit (Subgroup.closure A) i) : Nav M e O C := by
  classical
  intro X xn xo b bo
  let D := action A b
  let A' : DFA A O := {start:=⟨b,bo⟩,accept:=Set.univ,step:=fun x g => ⟨g.val x.val,(keep g.val g.property x.val).mpr x.property⟩}
  have lift (x : O) (w : List A) : (A'.evalFrom x w).val=D.evalFrom x.val w := by
    induction w generalizing x with
    | nil => rfl
    | cons g w ih => exact ih (A'.step x g)
  have strong (x y : O) : ∃ w : List A,A'.evalFrom x w=y := by
    obtain ⟨g,eq⟩ := reach x.val x.property y.val y.property
    obtain ⟨w,act⟩ := positive A b g
    exact ⟨w,Subtype.ext ((lift x w).trans ((act x.val).trans eq))⟩
  let T := univ.filter (fun x : O => x.val∈X)
  have into : T.image Subtype.val=X := by ext i;simpa [T] using xo (x:=i)
  have tc : T.card=X.card := by rw [←into,card_image_of_injective _ Subtype.val_injective]
  have tn : T.Nonempty := by rw [←card_pos,tc];exact xn.card_pos
  let y : O := ⟨b,bo⟩
  have some : ∃ x∈T,∃ w : List A,w.length≤O.card-X.card ∧ A'.evalFrom x w=y := by
    by_contra! bad
    let E : Finset O := univ.erase y
    have ep : E≠univ := by
      intro eq
      have hy : y∈E := eq ▸ mem_univ y
      exact notMem_erase y univ hy
    have h := short_ball A' strong T E tn ep (O.card-X.card) (by
      intro x hx w wl;exact mem_erase.mpr ⟨bad x hx w wl,mem_univ _⟩)
    have ec : E.card=O.card-1 := by simp [E,Fintype.card_coe]
    have le := card_le_card xo
    have po : 0<O.card := card_pos.mpr ⟨b,bo⟩
    omega
  obtain ⟨x,hx,w,wl,hit⟩ := some
  obtain ⟨g,act,z,zl,rawg⟩ := realize M e A C raw b w
  have stay (i : I) (u : List A) : D.evalFrom i u∈O ↔ i∈O := by
    induction u generalizing i with
    | nil => rfl
    | cons a u ih => exact (ih (a.val i)).trans (keep a.val a.property i)
  refine ⟨g,⟨z,zl.trans (Nat.mul_le_mul_right _ wl),rawg⟩,fun i => (act i) ▸ stay i w,?_⟩
  exact mem_image.mpr ⟨x.val,(mem_filter.mp hx).2,((act x.val).symm.trans (lift x w).symm).trans (congrArg Subtype.val hit)⟩

#print axioms in_orbit
end PoolRows
