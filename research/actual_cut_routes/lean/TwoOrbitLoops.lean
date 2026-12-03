import SaturatedSeparation
import AbsorbingRoute

/-! Positive loops of length at most 2|B|-1 at a point suffice to keep
an equivalence class invariant under its full stabilizer. The proof
only synchronizes the ends of real positive words; no inverse is spent. -/
namespace TwoOrbitLoops
open SaturatedSeparation
variable {I B A : Type*} [Fintype B] [DecidableEq B]

theorem short (h : A → B → B) (x y : B) (reaches : ∃ u : List A,walk h x u=y) :
    ∃ w : List A,w.length≤Fintype.card B-1 ∧ walk h x w=y := by
  let M : DFA A B:=⟨fun q a => h a q,x,∅⟩
  have same (u : List A) (q : B) : M.evalFrom q u=walk h q u := by
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (h a q)
  obtain ⟨u,hit⟩:=reaches
  obtain ⟨w,wl,hr⟩:=AbsorbingRoute.path M x y ⟨u,(same u x).trans hit⟩
  exact ⟨w,wl,(same w x).symm.trans hr⟩

theorem stabilizer [Fintype I] [DecidableEq I] (g : A → I → I) (h : A → B → B) (xi : I) (b : B) (R : Setoid I)
    (invariant : ∀ a x y,R.r (g a x) (g a y) ↔ R.r x y)
    (connected : ∀ x y : B,∃ w : List A,walk h x w=y)
    (tested : ∀ w : List A,w.length≤2*Fintype.card B-1 → walk h b w=b → R.r xi (walk g xi w)) :
    ∀ w : List A,walk h b w=b → R.r xi (walk g xi w) := by
  classical
  have bp : 0<Fintype.card B:=Fintype.card_pos_iff.mpr ⟨b⟩
  have there (j : B) := short h b j (connected b j)
  have back (j : B) := short h j b (connected j b)
  choose t tl traj using there
  choose s sl home using back
  have word (w : List A) (x y : I) : R.r (walk g x w) (walk g y w) ↔ R.r x y := by
    induction w generalizing x y with
    | nil => rfl
    | cons a w ih => exact (ih _ _).trans (invariant a x y)
  have compare (j : B) (a : A) : R.r (g a (walk g xi (t j))) (walk g xi (t (h a j))) := by
    let k:=h a j
    apply (word (s k) _ _).mp
    have u:=tested ((t j++[a])++s k) (by simp;have l:=tl j;have z:=sl k;omega) (by
      rw [append,append,traj];exact home k)
    have v:=tested (t k++s k) (by simp;have l:=tl k;have z:=sl k;omega) (by rw [append,traj,home])
    simp only [append,walk] at u v
    exact R.iseqv.trans (R.iseqv.symm u) v
  have follows (w : List A) : R.r (walk g xi w) (walk g xi (t (walk h b w))) := by
    induction w using List.reverseRecOn with
    | nil => exact tested (t b) (by have z:=tl b;omega) (traj b)
    | append_singleton w a ih =>
      simp only [append,walk]
      exact R.iseqv.trans ((invariant a _ _).mpr ih) (compare _ a)
  intro w loop
  have atRoot:=follows w
  rw [loop] at atRoot
  exact R.iseqv.trans (tested (t b) (by have z:=tl b;omega) (traj b)) (R.iseqv.symm atRoot)

#print axioms short
#print axioms stabilizer
end TwoOrbitLoops
