import TightOdd

/-! A three-arm bound in a component outside a shortest odd cycle.
Walks carry only the parity of their two endpoint labels. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} {R : I → I → Prop} {c : I → Fin 2} {n m : ℕ} {x y z : I}

def Road (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y : I) :=
  Walk R n x y ∧ ((c x).val+n)%2=(c y).val

theorem Road.nil (x : I) : Road R c 0 x x :=
  ⟨.nil x,by have := (c x).isLt; omega⟩

theorem Road.one (h : R x y) (ne : c x≠c y) : Road R c 1 x y := by
  have a:=(c x).isLt
  have b:=(c y).isLt
  have d : (c x).val≠(c y).val:=fun e => ne (Fin.ext e)
  exact ⟨.one h,by omega⟩

theorem Road.rev (s : ∀ i j,R i j → R j i) (p : Road R c n x y) : Road R c n y x :=
  ⟨p.1.rev s,by have := p.2; have := (c x).isLt; omega⟩

theorem Road.cat (p : Road R c n x y) (q : Road R c m y z) : Road R c (n+m) x z :=
  ⟨p.1.cat q.1,by have a:=p.2; have b:=q.2; omega⟩

def Arms (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y z : I) :=
  ∃ (b : I) (i j k : ℕ),i+j+k<n ∧ Road R c i x b ∧ Road R c j y b ∧ Road R c k z b

theorem Arms.rot (h : Arms R c n x y z) : Arms R c n y z x := by
  obtain ⟨b,i,j,k,d,p,q,u⟩:=h
  exact ⟨b,j,k,i,by omega,q,u,p⟩

theorem Arms.step (p : Road R c 1 x y) {w : I} (h : Arms R c n y z w) :
    Arms R c (n+1) x z w := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨b,1+i,j,k,by omega,p.cat r,q,u⟩

theorem Arms.double (s : ∀ i j,R i j → R j i) (p : Road R c 1 x y)
    (h : Arms R c n y y z) : Arms R c (n+1) x x z := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨x,0,0,k+(i+1),by omega,.nil x,.nil x,u.cat ((r.rev s).cat (p.rev s))⟩

variable [DecidableEq I]

def TreeBound (R : I → I → Prop) (c : I → Fin 2) (T : Finset I) :=
  ∀ x∈T,∀ y∈T,∀ z∈T,Arms R c T.card x y z

theorem grow (s : ∀ i j,R i j → R j i) {T : Finset I} (h : TreeBound R c T)
    (out : x∉T) (atY : y∈T) (p : Road R c 1 x y) : TreeBound R c (insert x T) := by
  intro a ha b hb d hd
  rw [card_insert_of_notMem out]
  simp only [mem_insert] at ha hb hd
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hd with hd|hd <;> subst_vars
  · exact ⟨_,0,0,0,by omega,.nil _,.nil _,.nil _⟩
  · exact Arms.double s p (h y atY y atY _ hd)
  · exact (Arms.double s p (h y atY y atY _ hb)).rot
  · exact Arms.step p (h y atY _ hb _ hd)
  · exact (Arms.double s p (h y atY y atY _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ hd _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ ha _ hb)).rot
  · obtain ⟨v,i,j,k,l,r,q,u⟩:=h a ha b hb d hd
    exact ⟨v,i,j,k,by omega,r,q,u⟩

theorem piece (s : ∀ i j,R i j → R j i) (X : Finset I) (ne : X.Nonempty)
    (ok : ∀ i∈X,∀ j∈X,R i j → c i≠c j) :
    ∃ T : Finset I,T.Nonempty ∧ T⊆X ∧ TreeBound R c T ∧
      ∀ x∈X,∀ y∈T,R x y → x∈T := by
  classical
  obtain ⟨a,ha⟩:=ne
  let F:=X.powerset.filter fun T => a∈T ∧ TreeBound R c T
  have non : F.Nonempty := by
    refine ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp,?_⟩⟩
    intro x hx y hy z hz
    simp only [mem_singleton] at hx hy hz
    subst x; subst y; subst z
    exact ⟨a,0,0,0,by simp,.nil _,.nil _,.nil _⟩
  obtain ⟨T,ht,maximal⟩:=exists_max_image F card non
  obtain ⟨sub,atA,b⟩:=mem_filter.mp ht
  have st:=mem_powerset.mp sub
  refine ⟨T,⟨a,atA⟩,st,b,?_⟩
  intro x hx y hy e
  by_contra out
  have h : insert x T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx st),
    mem_insert_of_mem atA,grow s b out hy (.one e (ok x hx y (st hy) e))⟩
  have w:=maximal _ h
  rw [card_insert_of_notMem out] at w
  omega

#print axioms piece
end LongReturns.OddProjection
