import CrossSeed

/-! The product action on two orbits of coprime size is transitive. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth
variable {α Q I G Z : Type*}

private theorem projectDiv (A : DFA G Z) (D : DFA G I)
    (X : Finset Z) (Y : Finset I) (f : Z → I)
    (step : ∀ z g, f (A.step z g) = D.step (f z) g)
    (perm : ∀ g, Function.Injective (fun z => A.step z g))
    (st : ∀ z∈X,∀ g,A.step z g ∈ X)
    (sub : ∀ z∈X, f z ∈ Y)
    (pos : Y.Nonempty)
    (full : ∀ i∈Y,∀ j∈Y,∃ w : List G,D.evalFrom i w=j) :
    Y.card ∣ X.card := by
  classical
  let part (i : I) := X.filter (fun z => f z=i)
  have move (i j : I) (r : ∃ w : List G,D.evalFrom i w=j) :
      (part i).card ≤ (part j).card := by
    obtain ⟨w,rfl⟩ := r
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      apply ih.trans
      rw [←card_image_of_injective _ (perm g)]
      apply card_le_card
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨xx,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨st x xx g,by rw [step,eq];rfl⟩
  obtain ⟨u,hu⟩ := pos
  refine ⟨(part u).card,?_⟩
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=Y) (f:=f) (fun z hz => sub z hz)]
  exact sum_const_nat (fun i hi =>
    le_antisymm (move i u (full i hi u hu)) (move u i (full u hu i hi)))

theorem productOrbit [Fintype I] (D : DFA G I) (U V : Finset I)
    (cop : Nat.Coprime U.card V.card)
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (stU : ∀ i∈U,∀ g,D.step i g∈U)
    (stV : ∀ j∈V,∀ g,D.step j g∈V)
    (fullU : ∀ i∈U,∀ j∈U,∃ w : List G,D.evalFrom i w=j)
    (fullV : ∀ i∈V,∀ j∈V,∃ w : List G,D.evalFrom i w=j)
    (i : I) (hi : i∈U) (j : I) (hj : j∈V) (x : I) (hx : x∈U) (y : I) (hy : y∈V) :
    ∃ w : List G,w.length ≤ U.card*V.card-1 ∧ D.evalFrom i w=x ∧ D.evalFrom j w=y := by
  classical
  let A : DFA G (I×I) := ⟨fun t g => (D.step t.1 g,D.step t.2 g),(i,j),Set.univ⟩
  have ap (g : G) : Function.Injective (fun t => A.step t g) := by
    intro u v eq
    exact Prod.ext (perm g (congrArg Prod.fst eq)) (perm g (congrArg Prod.snd eq))
  let X := univ.filter (fun t => ∃ w : List G,A.evalFrom (i,j) w=t)
  have initial : (i,j)∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
  have st (z : I×I) (hz : z∈X) (g : G) : A.step z g∈X := by
    obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,w++[g],by rw [DFA.evalFrom_of_append];rfl⟩
  have stays (w : List G) : A.evalFrom (i,j) w∈U ×ˢ V := by
    induction w using List.reverseRecOn with
    | nil => exact mem_product.mpr ⟨hi,hj⟩
    | append_singleton w g ih =>
      obtain ⟨p,q⟩ := mem_product.mp ih
      rw [DFA.evalFrom_of_append]
      exact mem_product.mpr ⟨stU _ p g,stV _ q g⟩
  have sub : X ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
    exact stays w
  have ux := projectDiv A D X U Prod.fst (fun _ _ => rfl) ap st
    (fun _ hz => (mem_product.mp (sub hz)).1) ⟨i,hi⟩ fullU
  have vx := projectDiv A D X V Prod.snd (fun _ _ => rfl) ap st
    (fun _ hz => (mem_product.mp (sub hz)).2) ⟨j,hj⟩ fullV
  have eq : X = U ×ˢ V := eq_of_subset_of_card_le sub (by
    rw [card_product]
    exact Nat.le_of_dvd (card_pos.mpr ⟨_,initial⟩) (cop.mul_dvd_of_dvd_of_dvd ux vx))
  have hit : (x,y)∈X := by rw [eq];exact mem_product.mpr ⟨hx,hy⟩
  obtain ⟨v,vh⟩ := (mem_filter.mp hit).2
  obtain ⟨w,out,wl⟩ := FiveWindow.short_exit A (i,j) (X.erase (x,y))
    ⟨v,by rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hit,eq,card_product] at wl
  have endeq : A.evalFrom (i,j) w=(x,y) := by
    by_contra ne
    exact out (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,w,rfl⟩⟩)
  have forms (w : List G) : A.evalFrom (i,j) w = (D.evalFrom i w,D.evalFrom j w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih => simp only [DFA.evalFrom_of_append,ih];rfl
  rw [forms] at endeq
  exact ⟨w,wl,Prod.mk.inj endeq⟩

#print axioms productOrbit
end LongReturns.OrbitWindow
/- A single affordable pair controls all pairs through two short orbits. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive WeightedBallGrowth
variable {α Q I : Type*}

theorem twoTail [Fintype I] [DecidableEq I] [Fintype Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty)
    (l : ℕ) (lk : l≤k)
    (stable : Stable (action M e c k) (fun u => u.val.length≤l) U)
    (chain : ∀ X Y : Finset I,X.Nonempty → X⊂Y → Y≠univ →
      Stable (action M e c k) (fun u => u.val.length≤l) X →
      Stable (action M e c k) (fun u => u.val.length≤l) Y → False)
    (B : ℕ) (i j : I) (ne : i ≠ j) (ed : Cheap M B (e i) (e j)) (x y : Q) :
    Cheap M (Fintype.card Q-2+1+(B+(Fintype.card I-2)*(k+1)+(U.card*Uᶜ.card-1)*(l+1))) x y := by
  classical
  let D := action M e c l
  have short (W : Finset I) (s : Stable (action M e c k) (fun u => u.val.length≤l) W) :
      ∀ i∈W,∀ g,D.step i g∈W := fun i hi g => s i hi ⟨g.val,g.property.trans lk⟩ g.property
  have inside (W : Finset I) (proper : W≠univ)
      (s : Stable (action M e c k) (fun u => u.val.length≤l) W) :
      ∀ i∈W,∀ j∈W,∃ w : List (Letter α l),D.evalFrom i w=j := by
    intro i hi j hj
    let X := univ.filter (fun t => ∃ w : List (Letter α l),D.evalFrom i w=t)
    have xi : i∈X := mem_filter.mpr ⟨mem_univ _,[],rfl⟩
    have sub : X⊆W := by
      intro t ht
      obtain ⟨w,rfl⟩ := (mem_filter.mp ht).2
      clear ht
      induction w using List.reverseRecOn with
      | nil => exact hi
      | append_singleton w g ih => rw [DFA.evalFrom_of_append];exact short W s _ ih g
    have st : Stable (action M e c k) (fun u => u.val.length≤l) X := by
      intro t ht g gl
      obtain ⟨w,rfl⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,w++[⟨g.val,gl⟩],by rw [DFA.evalFrom_of_append];rfl⟩
    have eq : X=W := by
      by_contra bad
      exact chain X W ⟨i,xi⟩ (ssubset_of_subset_of_ne sub bad) proper st s
    exact (mem_filter.mp (show j∈X by rw [eq]; exact hj)).2
  have dual : Stable (action M e c k) (fun u => u.val.length≤l) Uᶜ := by
    intro i hi g gl
    apply mem_compl.mpr
    exact fun h => mem_compl.mp hi
      ((reflect M e c l k lk (fun _ d => perm _ (d.trans lk)) U stable _ gl i).mp h)
  have up : U≠univ := by
    obtain ⟨i,hi⟩ := neg
    exact fun h => mem_compl.mp hi (by rw [h];exact mem_univ _)
  have vp : Uᶜ≠univ := by
    obtain ⟨i,hi⟩ := pos
    exact fun h => mem_compl.mp (show i∈Uᶜ by rw [h];exact mem_univ _) hi
  have cop : Nat.Coprime U.card Uᶜ.card := by
    rw [card_compl,Nat.coprime_sub_self_right U.card_le_univ]
    exact (Nat.coprime_of_lt_prime (card_pos.mpr pos).ne'
      (lt_of_le_of_ne U.card_le_univ (fun h => up (eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,h])))) prime).symm
  obtain ⟨p,ph,q,qh,hit⟩ := crossSeed M a e c entry prime k perm full U pos neg B i j ne ed
  apply crossTail M a e c entry prime k perm full U pos neg _ _ x y
  intro r rh t th
  obtain ⟨w,wl,u,v⟩ := productOrbit D U Uᶜ cop
    (fun g => perm g.val (g.property.trans lk)) (short _ stable) (short _ dual)
    (inside _ up stable) (inside _ vp dual) r rh t th p ph q qh
  obtain ⟨z,zl,ze⟩ := pullEdge M a e c entry l w (B+(Fintype.card I-2)*(k+1)) r t
    (by change Cheap M _ (e (D.evalFrom r w)) (e (D.evalFrom t w));rw [u,v];exact hit)
  exact ⟨z,zl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wl) _),ze⟩
#print axioms twoTail
end LongReturns.OrbitWindow
