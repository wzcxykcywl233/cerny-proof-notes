import KernelTickets
import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

/-! Pay the physical length of a genuine, chosen sequence of Pin sandwiches
under a bound on old blocks left alone by each nonterminal compression. -/
namespace KernelSandwich
open Finset KernelTickets
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

def image (M : DFA α Q) (u : List α) := univ.image (fun q => M.evalFrom q u)

def rank (M : DFA α Q) (u : List α) := (image M u).card

def run (u z : List α) := u++z++u

def next (M : DFA α Q) (u z : List α) (i : Q) := M.evalFrom i (z++u)

theorem actual (M : DFA α Q) (u z : List α) : image M (run u z)=(image M u).image (next M u z) := by
  ext y;simp [image,run,next,DFA.evalFrom_of_append,image_image,Function.comp_def]

theorem pos (M : DFA α Q) (u : List α) : 0<rank M u :=
  Finset.card_pos.mpr ⟨M.evalFrom M.start u,mem_image_of_mem _ (mem_univ M.start)⟩

/-- Keep the actual middle word supplied by the short-fiber-collision lemma. -/
theorem choose (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α) (size : 2≤rank M u) :
    ∃ z : List α,z.length≤Fintype.card Q-rank M u+1 ∧ rank M (run u z)<rank M u := by
  classical
  let R:=image M u
  let f : Q → R := fun q => ⟨M.evalFrom q u,mem_image_of_mem _ (mem_univ q)⟩
  have onto : Function.Surjective f := by
    rintro ⟨i,hi⟩;obtain ⟨q,_,eq⟩:=mem_image.mp hi;exact ⟨q,Subtype.ext eq⟩
  obtain ⟨z,zl,collision⟩ := short_fiber_collision M hs f onto Subtype.val (by simpa only [Fintype.card_coe,R,rank] using size)
  refine ⟨z,by simpa only [Fintype.card_coe,R,rank] using zl,?_⟩
  unfold rank;rw [actual]
  apply lt_of_le_of_ne card_image_le
  intro eq
  have inj := injOn_of_card_image_eq eq
  apply collision;intro i j same
  apply Subtype.ext
  apply inj i.property j.property
  simpa only [next,DFA.evalFrom_of_append] using congrArg Subtype.val same

/-- Only middles actually chosen along the route need satisfy the condition. -/
theorem selected (M : DFA α Q) (c : ℕ) (Good : List α → Prop)
    (step : ∀ u,Good u → 2≤rank M u → ∃ z : List α,z.length≤Fintype.card Q-rank M u+1 ∧
      rank M (run u z)<rank M u ∧ Good (run u z) ∧
      (c+1<rank M u → (unmerged (image M u) (next M u z)).card≤c)) (v : List α) (gv : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+(Fintype.card Q-1)≤credit c (rank M v)*(v.length+(Fintype.card Q-1)) := by
  let N:=Fintype.card Q
  have loop (k : ℕ) : ∀ u : List α,Good u → rank M u=k → ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+(N-1)≤credit c k*(u.length+(N-1)) := by
    induction k using Nat.strong_induction_on with
    | h k prev =>
      intro u gu r
      have kp : 0<k := r ▸ pos M u
      by_cases small : k≤1
      · have one : k=1 := by omega
        refine ⟨u,sync_of_one M (r.trans_le small),by simp [one,credit]⟩
      obtain ⟨z,zl,less,good,solo⟩ := step u gu (by omega)
      let w:=run u z
      have jp := pos M w
      have lt : rank M w<k := less.trans_le r.le
      obtain ⟨f,fh,fl⟩ := prev (rank M w) lt w good rfl
      have track : c+1<k → 2*rank M w≤k+c := by
        intro high
        have bound:=double_le (image M u) (next M u z)
        have fee:=solo (r ▸ high)
        change 2*((image M u).image (next M u z)).card≤_ at bound
        rw [←actual] at bound;change 2*rank M w≤rank M u+_ at bound
        omega
      have shorter : w.length ≤ 2*u.length+(N-1) := by
        dsimp [w,run];simp only [List.length_append];change z.length≤N-rank M u+1 at zl
        have maxRank : rank M u≤N := (image M u).card_le_univ
        omega
      have dec:=credit_step jp lt track
      refine ⟨f,fh,fl.trans ?_⟩
      calc credit c (rank M w)*(w.length+(N-1)) ≤ credit c (rank M w)*(2*(u.length+(N-1))) := Nat.mul_le_mul_left _ (by omega)
           _ = (2*credit c (rank M w))*(u.length+(N-1)) := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ dec
  exact loop _ v gv rfl

/-- Direct raw-table test: for every available short true rank drop, examine
    its actual surviving old fibres. Pin supplies the requisite move. -/
theorem raw (M : DFA α Q) (hs : M.IsSynchronizing) (c : ℕ) (Good : List α → Prop)
    (closed : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → Good (run u z))
    (cap : ∀ u,Good u → c+1<rank M u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 →
      rank M (run u z)<rank M u → (unmerged (image M u) (next M u z)).card≤c)
    (v : List α) (known : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+(Fintype.card Q-1)≤credit c (rank M v)*(v.length+(Fintype.card Q-1)) := by
  apply selected M c Good _ v known
  intro u h need;obtain ⟨z,zl,less⟩:=choose M hs u need
  exact ⟨z,zl,less,closed u h z zl less,fun hi => cap u h hi z zl less⟩

#print axioms choose
#print axioms selected
#print axioms raw
end KernelSandwich
