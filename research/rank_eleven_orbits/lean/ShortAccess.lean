import TightOdd

/-! Short access to a complete bipartite subgraph forces a two-colouring
on the reached part, with no connectedness hypothesis on the rest. -/
namespace LongReturns.OrbitFee
open Finset OddCycle
variable {I : Type} {R : I→I→Prop} {A B : Finset I}

def Access (R : I→I→Prop) (A B : Finset I) (s : ℕ) (i : I) :=
  ∃ d : ℕ,∃ x, d≤ s ∧ (x∈A ∨ x∈B) ∧ Walk R d i x

theorem paintFrom (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (A B : Finset I) (an : A.Nonempty) (bn : B.Nonempty) (ab : Disjoint A B)
    (full : ∀ i∈A,∀ j∈B,R i j)
    (s : ℕ) (nog : ∀ m,m<2*s+4 → ¬ClosedOdd R m)
    (U : Finset I) (way : ∀ i∈U,Access R A B s i) :
    ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,R i j → col i≠col j := by
  classical
  obtain ⟨a,ha⟩:=an
  obtain ⟨b,hb⟩:=bn
  have hways (i : U) := way _ i.property
  unfold Access at hways
  choose d x info using hways
  let side (z : I) : ℕ := if z∈A then 0 else 1
  let c (i : U) : Fin 2 := ⟨(d i+side (x i))%2,by omega⟩
  have bridge (p q : I) (hp : p∈A ∨ p∈B) (hq : q∈A ∨ q∈B) :
      ∃ t : ℕ,t≤2 ∧ t%2=(side p+side q)%2 ∧ Walk R t p q := by
    have outside (z : I) (hz : z∈B) : z∉A:=fun h => disjoint_left.mp ab h hz
    rcases hp with u|u <;> rcases hq with v|v
    · exact ⟨2,le_rfl,by simp [side,u,v],(Walk.one (full _ u b hb)).cat
        (.one (sym _ _ (full _ v b hb)))⟩
    · exact ⟨1,by decide,by simp [side,u,outside _ v],.one (full _ u _ v)⟩
    · exact ⟨1,by decide,by simp [side,v,outside _ u],.one (sym _ _ (full _ v _ u))⟩
    · exact ⟨2,le_rfl,by simp [side,outside _ u,outside _ v],
        (Walk.one (sym _ _ (full a ha _ u))).cat (.one (full a ha _ v))⟩
  have good (i j : U) (h : R i.val j.val) : c i≠c j := by
    intro eq
    obtain ⟨il,ix,ip⟩:=info i
    obtain ⟨jl,jx,jp⟩:=info j
    obtain ⟨t,tl,tp,walk⟩:=bridge _ _ ix jx
    have parity : (d i+side (x i))%2=(d j+side (x j))%2 := congrArg Fin.val eq
    exact nog (d i+t+d j+1) (by omega)
      ⟨by omega,_,((ip.cat walk).cat (jp.rev sym)).cat (.one (sym _ _ h))⟩
  refine ⟨fun i => if h : i∈U then c ⟨i,h⟩ else 0,?_⟩
  intro i hi j hj edge
  simp only [dif_pos hi,dif_pos hj]
  exact good ⟨i,hi⟩ ⟨j,hj⟩ edge

variable [DecidableEq I]

def Region (X : Finset (Finset I)) := X.biUnion id

theorem inside {X : Finset (Finset I)} {i : I} :
    i∈Region X ↔ ∃ V∈X,i∈V := by simp [Region]

/-- Either start at a pair of cells joined by all the low-budget
edges, or stop on a closed proper region as soon as no edge of
the high-budget graph leaves it. -/
theorem expand (R S : I→I→Prop) (P : Finset (Finset I))
    (spread : ∀ U∈P,∀ V∈P,∀ i∈U,∀ j∈V,S i j → ∀ x∈U,∃ y∈V,R x y)
    (cover : ∀ i,∃ V∈P,i∈V)
    (A B : Finset I) (an : A.Nonempty) (ap : A∈P) (bp : B∈P) (ne : A≠B) :
    ∃ W : Finset I,W.Nonempty ∧ (∀ i∈W,∀ j∉W,¬S j i) ∧
      ∀ i∈W,Access R A B (P.card-2) i := by
  classical
  have grow (n : ℕ) (X : Finset (Finset I)) (sub : X⊆P) (size : X.card+n=P.card)
      (pos : (Region X).Nonempty)
      (way : ∀ i∈Region X,Access R A B (X.card-2) i) (two : 2≤X.card) :
      ∃ W : Finset I,W.Nonempty ∧ (∀ i∈W,∀ j∉W,¬S j i) ∧
        ∀ i∈W,Access R A B (P.card-2) i := by
    induction n generalizing X with
    | zero =>
      have eq : X=P := eq_of_subset_of_card_le sub (by omega)
      refine ⟨Region X,pos,fun i _ j hj _ => hj (inside.mpr ?_),by simpa only [eq] using way⟩
      rw [eq];exact cover j
    | succ n ih =>
      by_cases close : ∀ i∈Region X,∀ j∉Region X,¬S j i
      · refine ⟨Region X,pos,close,?_⟩
        intro i hi
        obtain ⟨d,x,h,mem,p⟩:=way i hi
        exact ⟨d,x,by omega,mem,p⟩
      push Not at close
      obtain ⟨i,hi,j,hj,edge⟩:=close
      obtain ⟨V,hV,iv⟩:=inside.mp hi
      obtain ⟨U,hU,ju⟩:=cover j
      have fresh : U∉X := fun hu => hj (inside.mpr ⟨_,hu,ju⟩)
      have add:=card_insert_of_notMem fresh
      have inc : Region X⊆Region (insert U X) := by
        intro x hx
        obtain ⟨Y,hy,m⟩:=inside.mp hx
        exact inside.mpr ⟨_,mem_insert_of_mem hy,m⟩
      refine ih (insert U X) (insert_subset hU sub) (by omega) (pos.mono inc) ?_ (by omega)
      intro x hx
      obtain ⟨Y,hy,xy⟩:=inside.mp hx
      rcases mem_insert.mp hy with rfl|old
      · obtain ⟨y,yv,h⟩:=spread _ hU _ (sub hV) _ ju _ iv edge x xy
        obtain ⟨d,z,le,m,p⟩:=way y (inside.mpr ⟨_,hV,yv⟩)
        exact ⟨1+d,z,by omega,m,(Walk.one h).cat p⟩
      obtain ⟨d,z,le,m,p⟩:=way x (inside.mpr ⟨_,old,xy⟩)
      exact ⟨d,z,by omega,m,p⟩
  have sub : ({A,B} : Finset (Finset I))⊆P := insert_subset ap (singleton_subset_iff.mpr bp)
  have len := card_le_card sub
  obtain ⟨x,hx⟩:=an
  refine grow (P.card-2) {A,B} sub (by rw [card_pair ne] at *;omega)
    ⟨x,inside.mpr ⟨A,by simp,hx⟩⟩ ?_ (by rw [card_pair ne])
  intro i hi
  refine ⟨0,i,Nat.zero_le _,?_,.nil _⟩
  obtain ⟨V,hv,v⟩:=inside.mp hi
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact Or.inl v
  · exact Or.inr v

#print axioms paintFrom
#print axioms expand
end LongReturns.OrbitFee
