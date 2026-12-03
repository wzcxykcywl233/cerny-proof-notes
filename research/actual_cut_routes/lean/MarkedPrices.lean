import PhysicalOrbitLayers

/-! Simultaneous bounds on every price threshold of a single positive walk. -/
namespace MarkedPrices
variable {A I C : Type*}

def cost (price : A → ℕ) (u : List A) := (u.map price).sum

@[simp] theorem cost_nil (p : A → ℕ) : cost p []=0 := rfl
@[simp] theorem cost_cons (p : A → ℕ) (a : A) (w : List A) :
    cost p (a::w)=p a+cost p w := rfl
@[simp] theorem cost_append (p : A → ℕ) (u v : List A) :
    cost p (u++v)=cost p u+cost p v := by simp [cost]

def least (M : DFA A I) (price : A → ℕ) (x : I) (w : List A) :=
    ∀ v : List A,M.evalFrom x v=M.evalFrom x w → cost price w≤cost price v

theorem choose (M : DFA A I) (price : A → ℕ) (x y : I) (reach : ∃ v : List A,M.evalFrom x v=y) :
    ∃ w : List A,M.evalFrom x w=y ∧ least M price x w := by
  classical
  let good (n : ℕ) := ∃ u : List A,M.evalFrom x u=y ∧ cost price u=n
  have ex : ∃ n,good n := by obtain ⟨v,hit⟩:=reach;exact ⟨_,v,hit,rfl⟩
  obtain ⟨w,hit,sc⟩:=Nat.find_spec ex
  refine ⟨w,hit,?_⟩
  intro v same
  rw [sc]
  exact Nat.find_min' ex ⟨v,same.trans hit,rfl⟩

def marks (M : DFA A I) (tag : I → C) (gate : A → Bool) (x : I) : List A → List C
  | [] => [tag x]
  | b::v => if gate b then tag x :: marks M tag gate (M.step x b) v else marks M tag gate (M.step x b) v

theorem occurs (M : DFA A I) (tag : I → C) (gate : A → Bool) (x : I) (w : List A)
    {o : C} (mem : o ∈ marks M tag gate x w) :
    ∃ u v : List A,w=u++v ∧ tag (M.evalFrom x u)=o := by
  induction w generalizing x with
  | nil =>
    exact ⟨[],[],rfl,by simpa [marks,eq_comm] using mem⟩
  | cons b w ih =>
    simp only [marks] at mem
    split at mem
    · rcases List.mem_cons.mp mem with h | h
      · exact ⟨[],b::w,rfl,h.symm⟩
      · obtain ⟨u,v,eq,found⟩:=ih _ h
        exact ⟨b::u,v,by simp [eq],found⟩
    · obtain ⟨u,v,eq,found⟩:=ih _ mem
      exact ⟨b::u,v,by simp [eq],found⟩

theorem distinct (M : DFA A I) (tag : I → C) (gate : A → Bool) (price : A → ℕ) (D : ℕ)
    (dear : ∀ a,gate a=true → D≤price a)
    (inside : ∀ x y,tag x=tag y → ∃ w : List A,M.evalFrom x w=y ∧ cost price w<D)
    (x : I) (w : List A) (minim : least M price x w) : (marks M tag gate x w).Nodup := by
  induction w generalizing x with
  | nil => simp [marks]
  | cons a w ih =>
    have tail : least M price (M.step x a) w := by
      intro v hit
      have h:=minim (a::v) hit
      simp only [cost_cons] at h;omega
    rw [marks]
    split
    next active =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih _ tail⟩
      intro repeats
      obtain ⟨u,v,rfl,endpt⟩:=occurs M tag gate (M.step x a) _ repeats
      obtain ⟨alt,new,less⟩:=inside x _ endpt.symm
      have eq : M.evalFrom x (alt++v)=M.evalFrom x (a::(u++v)) := by
        rw [DFA.evalFrom_of_append,new]
        change _=M.evalFrom (M.step x a) (u++v)
        rw [DFA.evalFrom_of_append]
      have no:=minim (alt++v) eq
      simp only [cost_cons,cost_append] at no
      have maximum:=dear a active
      omega
    next => exact ih _ tail

theorem size (M : DFA A I) (tag : I → C) (gate : A → Bool) (x : I) (w : List A) :
    (marks M tag gate x w).length= w.countP gate+1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [marks,List.countP_cons]
    split <;> simp_all

theorem charge [Fintype C] (M : DFA A I) (tag : I → C) (gate : A → Bool) (price : A → ℕ) (D : ℕ)
    (dear : ∀ a,gate a=true → D≤price a)
    (inside : ∀ x y,tag x=tag y → ∃ w : List A,M.evalFrom x w=y ∧ cost price w<D)
    (x : I) (w : List A) (minim : least M price x w) : w.countP gate+1≤Fintype.card C := by
  classical
  have h:=distinct M tag gate price D dear inside x w minim
  rw [←size M tag gate x w,←List.toFinset_card_of_nodup h]
  exact Finset.card_le_univ _

#print axioms charge
end MarkedPrices
