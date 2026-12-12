import OrbitWindow
/-! Distinct labels can be separated by any nontrivial cut when the
return action on a prime number of labels is transitive. -/
namespace LongReturns.OrbitWindow
open Finset SaturatedRows ChromaticFive
variable {α Q I G Z : Type*}

/-- Finite-state partition refinement, with the actual word length counted. -/
theorem shortTest [Fintype Q] (M : DFA α Q) (P : Q → Prop)
    (both : ∃ i j, P i ∧ ¬P j) (x y : Q)
    (same : ∀ w : List α,w.length ≤ Fintype.card Q-2 →
      (P (M.evalFrom x w) ↔ P (M.evalFrom y w))) :
    ∀ w : List α,P (M.evalFrom x w) ↔ P (M.evalFrom y w) := by
  classical
  let view (n : ℕ) (q : Q) (w : List α) := w.length ≤ n ∧ P (M.evalFrom q w)
  let V (n : ℕ) := univ.image (view n)
  have seed : 2 ≤ (V 0).card := by
    obtain ⟨i,j,pi,pj⟩ := both
    apply one_lt_card.mpr
    refine ⟨view 0 i,mem_image_of_mem _ (mem_univ _),
      view 0 j,mem_image_of_mem _ (mem_univ _),?_⟩
    intro eq
    exact pj (((congrFun eq []).mp ⟨by simp,pi⟩).2)
  obtain ⟨n,small,stable⟩ : ∃ n ≤ Fintype.card Q-2,(V (n+1)).card ≤ (V n).card := by
    by_contra! rise
    have grow (j : ℕ) (jl : j ≤ Fintype.card Q-2+1) : j+2 ≤ (V j).card := by
      induction j with
      | zero => exact seed
      | succ j ih =>
        have prev := ih (by omega)
        have inc := rise j (by omega)
        omega
    have large := grow _ le_rfl
    have top : (V (Fintype.card Q-2+1)).card ≤ Fintype.card Q := card_image_le.trans (by simp)
    omega
  let trim (v : List α → Prop) (w : List α) := w.length ≤ n ∧ v w
  have back (q : Q) : trim (view (n+1) q) = view n q := by
    funext w
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.trans (Nat.le_succ _),h.2⟩⟩
  have im : (V (n+1)).image trim = V n := by
    simp only [V,image_image,Function.comp_def,back]
  have inj : Set.InjOn trim (V (n+1)) :=
    card_image_iff.mp (le_antisymm card_image_le (by rw [im];exact stable))
  have lift (p q : Q) (h : view n p = view n q) : view (n+1) p = view (n+1) q :=
    inj (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
      (by rw [back,back,h])
  have keep (p q : Q) (h : view n p = view n q) (a : α) :
      view n (M.step p a) = view n (M.step q a) := by
    funext w
    simpa only [view,List.length_cons,Nat.add_le_add_iff_right,DFA.evalFrom_cons] using
      congrFun (lift _ _ h) (a::w)
  have init : view n x = view n y := by
    funext w
    apply propext
    exact and_congr_right (fun h => same w (h.trans small))
  intro w
  have last : view n (M.evalFrom x w) = view n (M.evalFrom y w) := by
    induction w using List.reverseRecOn with
    | nil => exact init
    | append_singleton w a ih => rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append];exact keep _ _ ih a
  simpa [view] using (congrFun last []).to_iff

/-- Equivariance on a transitive prime action forces any nonconstant
family of observations to separate all the labels. -/
theorem primeAction [Fintype I] (D : DFA G I) (prime : Nat.Prime (Fintype.card I))
    (perm : ∀ g,Function.Injective (fun i => D.step i g))
    (full : ∀ i j : I,∃ w : List G,D.evalFrom i w=j)
    (f : I → Z) (split : ∃ i j,f i ≠ f j)
    (keep : ∀ i j,f i=f j → ∀ g,f (D.step i g)=f (D.step j g)) :
    Function.Injective f := by
  classical
  let fiber (z : Z) := univ.filter (fun i : I => f i=z)
  have le (i j : I) : (fiber (f i)).card ≤ (fiber (f j)).card := by
    obtain ⟨w,rfl⟩ := full i j
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w g ih =>
      rw [DFA.evalFrom_of_append]
      apply ih.trans
      rw [←card_image_of_injective _ (perm g)]
      apply card_le_card
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_univ _,keep x _ (mem_filter.mp hx).2 g⟩
  intro i j eq
  have div : (fiber (f i)).card ∣ Fintype.card I := by
    rw [←card_univ,card_eq_sum_card_image f univ]
    apply Finset.dvd_sum
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact dvd_of_eq (le_antisymm (le i x) (le x i))
  rcases prime.eq_one_or_self_of_dvd _ div with one|all
  · obtain ⟨x,hx⟩ := card_eq_one.mp one
    have val (y : I) (hy : f y=f i) : y=x :=
      mem_singleton.mp (hx ▸ (show y∈fiber (f i) from mem_filter.mpr ⟨mem_univ _,hy⟩))
    exact (val i rfl).trans (val j eq.symm).symm
  · have every : fiber (f i)=univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,all])
    have val (x : I) : f x = f i := (mem_filter.mp
      (show x∈fiber (f i) by rw [every];exact mem_univ _)).2
    obtain ⟨u,v,ne⟩ := split
    exact (ne ((val u).trans (val v).symm)).elim

theorem crossTail [Fintype I] [DecidableEq I] [Fintype Q] (M : DFA α Q)
    (a : α) (e : I → Q) (c : Q → I) (entry : ∀ q,M.step q a=e (c q))
    (prime : Nat.Prime (Fintype.card I)) (k : ℕ)
    (perm : ∀ u : List α,u.length ≤ k → Function.Injective (ret M e c u))
    (full : ∀ i j : I, ∃ w : List (Letter α k),(action M e c k).evalFrom i w=j)
    (U : Finset I) (pos : U.Nonempty) (neg : Uᶜ.Nonempty) (B : ℕ)
    (cross : ∀ x ∈ U,∀ y ∈ Uᶜ,Cheap M B (e x) (e y)) (x y : Q) :
    Cheap M (Fintype.card Q-2+1+B) x y := by
  classical
  let P (q : Q) := c q ∈ U
  have both : ∃ i j, P (e i) ∧ ¬P (e j) := by
    obtain ⟨p,hp⟩ := pos
    obtain ⟨q,hq⟩ := neg
    have onto := Finite.surjective_of_injective (perm [] (by simp))
    obtain ⟨i,rfl⟩ := onto p
    obtain ⟨j,rfl⟩ := onto q
    exact ⟨i,j,hp,mem_compl.mp hq⟩
  have join (w : List α) (wl : w.length ≤ Fintype.card Q-2)
      (ed : Cheap M B (e (c (M.evalFrom x w))) (e (c (M.evalFrom y w)))) :
      Cheap M (Fintype.card Q-2+1+B) x y := by
    obtain ⟨v,vl,hit⟩ := ed
    refine ⟨w++[a]++v,by simp;omega,?_⟩
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,DFA.evalFrom_nil,entry] using hit
  by_contra fail
  have eq (w : List α) (wl : w.length ≤ Fintype.card Q-2) :
      P (M.evalFrom x w) ↔ P (M.evalFrom y w) := by
    constructor
    · intro hx
      by_contra hy
      exact fail (join w wl (cross _ hx _ (mem_compl.mpr hy)))
    · intro hy
      by_contra hx
      exact fail (join w wl (Cheap.symm (cross _ hy _ (mem_compl.mpr hx))))
  obtain ⟨i,j,hi,hj⟩ := both
  have same := shortTest M P ⟨e i,e j,hi,hj⟩ x y eq
  let f (i : I) (w : List α) := P (M.evalFrom (e i) w)
  have split : ∃ i j,f i ≠ f j :=
    ⟨i,j,fun h => hj ((congrFun h []).mp hi)⟩
  have inj : Function.Injective f := by
    apply primeAction (action M e c k) prime (fun g => perm g.val g.property) full f split
    intro i j h g
    funext w
    simpa only [f,action,DFA.evalFrom_of_append,DFA.evalFrom_cons,entry] using
      congrFun h (g.val++a::w)
  have endeq : f (c x)=f (c y) := by
    funext w
    exact propext (by simpa only [f,DFA.evalFrom_cons,entry] using same (a::w))
  apply fail
  apply join [] (by simp)
  change Cheap M B (e (c x)) (e (c y))
  rw [inj endeq]
  exact Cheap.refl _ _ _

#print axioms shortTest
#print axioms primeAction
#print axioms crossTail
end LongReturns.OrbitWindow
