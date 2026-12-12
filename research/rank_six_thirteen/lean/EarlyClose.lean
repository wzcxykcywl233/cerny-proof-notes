import EarlyCycle
/-! A singular return of cost at most four closes the projected five-cycle. -/
namespace LongReturns.EarlyThirteen
open Finset ChromaticFive FiveWindow.Pentagon
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1800000 in
theorem close (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (sur : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤3) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v)))
    (B : ℕ) (hit : PairIn M 3 B)
    (fail : ¬∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (B+8) (e i) (e j)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤121 := by
  classical
  obtain ⟨U,π,P,reps,iso,carry⟩ := rows M a e c entry B hit fail
  let r (w : List α) (i : J) := c (M.evalFrom (e i) w)
  have raw (w : List α) (i : J) : M.evalFrom (e i) (w++[a])=e (r w i) := by
    simp [r,DFA.evalFrom_of_append,entry]
  choose x xu xp using reps
  choose inv hi using onto (P v) (iso v vl)
  let A (i : K) := r v (x (inv i))
  have inside (i : K) : A i∈U := (carry v vl _ (xu _)).1
  have proj (i : K) : π (A i)=i := by
    change π (c (M.evalFrom (e _) v))=_
    rw [(carry v vl _ (xu _)).2,xp,hi]
  have ai : Function.Injective A := Function.LeftInverse.injective (show Function.LeftInverse π A from proj)
  have equal : univ.image A=univ.image (r v) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem _ (mem_univ (x (inv i)))
    rw [card_image_of_injective _ ai,card_univ,Fintype.card_fin]
    have le : (univ.image (r v)).card≤6 := by simpa [J] using (univ.image (r v)).card_le_univ
    have ne : (univ.image (r v)).card≠(univ : Finset J).card := by
      intro he
      exact bad (by simpa [r,Set.injOn_univ] using card_image_iff.mp he)
    rw [card_univ,Fintype.card_fin] at ne
    omega
  have canonical (i : J) : r v i=A (π (r v i)) := by
    have h : r v i∈univ.image A := by rw [equal];exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    rw [←hj,proj]
  let E := e ∘ A
  let C := π ∘ c
  let label := π ∘ Function.invFun e
  let W := e '' U
  have lab (i : J) : label (e i)=π i := by simp only [label,Function.comp_apply,Function.leftInverse_invFun ei i]
  have eqC (w : List α) (wl : w.length≤3) (i : K) : C (M.evalFrom (E i) w)=P w i :=
    (carry w wl _ (inside i)).2.trans (congrArg (P w) (proj i))
  have step (w : List α) (wl : w.length≤3) :
      ∀ q∈W,M.evalFrom q (w++[a])∈W ∧
         label (M.evalFrom q (w++[a]))=C (M.evalFrom (E (label q)) w) := by
    rintro _ ⟨j,hj,rfl⟩
    rw [raw,lab,lab,eqC w wl]
    exact ⟨⟨r w j,(carry w wl j hj).1,rfl⟩,(carry w wl j hj).2⟩
  have closeStep : ∀ q∈W,M.evalFrom q (v++[a])=E (P v (label q)) := by
    rintro _ ⟨j,hj,rfl⟩
    rw [raw,lab]
    have h : π (r v j)=P v (π j) := (carry v vl _ hj).2
    exact congrArg e ((canonical j).trans (congrArg A h))
  have cSur : Function.Surjective C := (Function.LeftInverse.surjective (show Function.LeftInverse π A from proj)).comp sur
  have act := travel M n reach a E C (ei.comp ai) cSur label W
    (fun i => ⟨_,inside i,rfl⟩) (fun i => (lab _).trans (proj i))
    (by intro w wl i j;rw [eqC w wl,eqC w wl,iso w wl])
    step (v++[a]) (by simp;omega) (P v) (iso v vl) closeStep
  let t := a::(v++[a])
  let d (q : Q) := π (r v (c q))
  have ent (q : Q) : M.evalFrom q t=E (d q) := by
    simp only [t,DFA.evalFrom_cons,entry,raw]
    exact congrArg e (canonical _)
  have ds : Function.Surjective d := by
    intro i
    obtain ⟨q,hq⟩ := sur (x (inv i))
    exact ⟨q,by unfold d;rw [hq];exact proj i⟩
  obtain ⟨u,ul,loss⟩ := short_fiber_collision M hs d ds E (by decide)
  obtain ⟨w,q,all,wl⟩ := FiveWindow.Pentagon.expand M E 20 act (u++t) _
    (fun i => by rw [DFA.evalFrom_of_append,ent]) loss
  refine ⟨t++w,⟨q,fun y => by rw [DFA.evalFrom_of_append,ent,all]⟩,?_⟩
  simp only [List.length_append] at wl ⊢
  have tl : t.length≤5 := by simp [t];omega
  simp [n,K] at ul
  omega

set_option maxHeartbeats 1800000 in
theorem bound (M : DFA α Q) (hs : M.IsSynchronizing) (n : Fintype.card Q=13)
    (reach : ∀ x y,∃ w : List α,M.evalFrom x w=y)
    (a : α) (rank : (univ.image (fun q => M.step q a)).card=6)
    (e : J → Q) (c : Q → J)
    (ei : Function.Injective e) (sur : Function.Surjective c) (entry : ∀ q,M.step q a=e (c q))
    (v : List α) (vl : v.length≤3) (bad : ¬Function.Injective (fun i => c (M.evalFrom (e i) v))) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤141 := by
  classical
  let t := a::(v++[a])
  have r5 : (univ.image (fun q => M.evalFrom q t)).card≤5 := ThirteenOdd.five_image M a e c entry v bad
  have tl : t.length≤5 := by simp [t];omega
  obtain ⟨five,four,_⟩ := SixPrice.costs M hs a rank t r5
  have b4 : PairIn M 4 25 := by
    intro f fi
    obtain ⟨i,j,ne,w,wl,h⟩ := four f fi
    exact ⟨i,j,ne,w,by omega,h⟩
  have three := triple M hs n a e c ei entry b4
  by_cases col : ∃ p : J → Fin 2,∀ i j,p i=p j → Cheap M (38+8) (e i) (e j)
  · obtain ⟨p,pc⟩ := col
    have two := ChromaticFourTail.step M hs (k:=2) (by decide) e [a] c entry p _ pc
    obtain ⟨u,ul,hu⟩ := drop M 5 _ five _ r5
    obtain ⟨x,xl,hx⟩ := drop M 4 _ four _ hu
    obtain ⟨y,yl,hy⟩ := drop M 3 _ three _ hx
    obtain ⟨z,zl,hz⟩ := drop M 2 _ two _ hy
    refine ⟨t++u++x++y++z,sync_of_one M (by
      simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz),?_⟩
    simp only [List.length_append,List.length_singleton] at zl ⊢
    omega
  obtain ⟨w,hw,b⟩ := close M hs n reach a e c ei sur entry v vl bad 38 three col
  exact ⟨w,hw,by omega⟩

#print axioms close
#print axioms bound
end LongReturns.EarlyThirteen
