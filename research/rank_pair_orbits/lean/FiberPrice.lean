import HajnalEscape

/-! The relation on labels requires a short merging word for every
physical pair from the two fibres. Different pairs can use different
words. A short shift need only expose one point with a singleton fibre. -/
namespace LongReturns.Window57
open Finset CommonCore ChromaticFive
variable {α Q I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
def Fibre (M : DFA α Q) (p : Q→I) (C : ℕ) (x y : I) : Prop :=
  ∀ i j : Q,p i=x → p j=y → Cheap M C i j

def FibreShift (M : DFA α Q) (p : Q→I) (H : ℕ) : Prop :=
  ∀ U : Finset I,U.Nonempty → U≠univ →
    ∃ (u : List α) (g : I→I) (i : I),u.length≤H ∧
      (∀ q : Q,p (M.evalFrom q u)=g (p q)) ∧ i∈U ∧ g i∉U ∧ (∀ j,g j=g i → j=i)

omit [DecidableEq I] in
private theorem raise (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : FibreShift M p H) :
    PushLayer (fun m => Fibre M p (C+m*H)) := by
  intro m U un proper
  obtain ⟨u,g,i,ul,move,hi,off,uniq⟩:=shift U un proper
  refine ⟨g,i,hi,off,uniq,?_⟩
  intro x y edge a b ax by'
  obtain ⟨w,wl,eq⟩:=edge (M.evalFrom a u) (M.evalFrom b u)
    (by rw [move,ax]) (by rw [move,by'])
  exact ⟨u++w,by rw [List.length_append,Nat.add_mul,one_mul];omega,
    by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];exact eq⟩

theorem fibrePrice (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : FibreShift M p H)
    (same : ∀ i,Fibre M p C i i)
    (start : ∃ x y,x≠y ∧ Fibre M p C x y)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+layers h*H) := by
  let R (m : ℕ):=Fibre M p (C+m*H)
  have more (m n : ℕ) (le : m≤n) (i j : I) (r : R m i j) : R n i j := by
    intro x y xi yj
    obtain ⟨w,wl,eq⟩:=r _ _ xi yj
    exact ⟨w,wl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right H le) C),eq⟩
  have first : ∃ x y,x≠y ∧ R 0 x y := by simpa [R] using start
  have refl (m : ℕ) (i : I) : R m i i :=
    more 0 m (by omega) i i (by simpa [R] using same i)
  have cap:=hajnalEscape R refl more (raise M p C H shift) first h small
  intro e _
  by_contra! no
  let f:=p ∘ e
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact no i j ne (refl (layers h) (f j) _ _ eq rfl)
  have ind : Independent (R (layers h)) (univ.image f) := by
    intro x hx y hy ne cheap
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact no i j (fun eq => ne (congrArg f eq)) (cheap (e i) (e j) rfl rfl)
  have :=cap _ ind
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
  omega

theorem projectedPrice (M : DFA α Q) (p : Q→I) (C H : ℕ)
    (shift : FibreShift M p H)
    (b : List α) (e : I→Q) (ei : Function.Injective e)
    (entry : ∀ q,M.evalFrom q b=e (p q))
    (price : PairIn M (Fintype.card I) C)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+b.length+layers h*H) := by
  apply fibrePrice M p _ H shift _ _ h small
  · intro i x y xi yi
    exact ⟨b,by omega,by rw [entry,entry,xi,yi]⟩
  let f:=Fintype.equivFin I
  obtain ⟨i,j,ne,w,wl,eq⟩:=price (e ∘ f.symm) (ei.comp f.symm.injective)
  refine ⟨f.symm i,f.symm j,fun h => ne (f.symm.injective h),?_⟩
  intro x y xi yj
  refine ⟨b++w,by rw [List.length_append];omega,?_⟩
  rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,entry,entry,xi,yj]
  exact eq

theorem permutationPrice (M : DFA α Q) (b : List α) (e : I→Q) (p : Q→I)
    (ei : Function.Injective e) (entry : ∀ q,M.evalFrom q b=e (p q))
    (H : ℕ)
    (perm : ∀ u : List α,u.length≤H → Function.Injective (fun i => p (M.evalFrom (e i) u)))
    (exit : ∀ U : Finset I,U.Nonempty → U≠univ →
      ∃ i∈U,∃ u : List α,u.length≤H ∧ p (M.evalFrom (e i) u)∉U)
    (C : ℕ) (price : PairIn M (Fintype.card I) C)
    (h : ℕ) (small : 2*h<Fintype.card I) :
    PairIn M (Fintype.card I-h) (C+b.length+layers h*(H+b.length)) := by
  apply projectedPrice M p C (H+b.length) _ b e ei entry price h small
  intro U pos proper
  obtain ⟨i,hi,u,ul,out⟩:=exit U pos proper
  refine ⟨b++u,fun t => p (M.evalFrom (e t) u),i,by rw [List.length_append];omega,?_,
    hi,out,fun _ eq => perm u ul eq⟩
  intro q
  rw [DFA.evalFrom_of_append,entry]

#print axioms fibrePrice
#print axioms projectedPrice
#print axioms permutationPrice
end LongReturns.Window57
