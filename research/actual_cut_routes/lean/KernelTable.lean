import KernelShape
import KernelHalf

/-! Physical entrances for the local two-histogram and diameter conditions. -/
namespace KernelTable
open Finset KernelTickets KernelSandwich KernelSpectrum
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

def arr (M : DFA α Q) (u : List α) (q : Q) := M.evalFrom q u

def histogramOverlap (M : DFA α Q) (u z : List α) := overlap univ (arr M u) (arr M (run u z))

def near (M : DFA α Q) (u z : List α) := ∃ a A b B : ℕ,
    (∀ i∈image M u,a≤degree univ (arr M u) i ∧ degree univ (arr M u) i≤A) ∧
    (∀ i∈image M (run u z),b≤degree univ (arr M (run u z)) i ∧ degree univ (arr M (run u z)) i≤B) ∧ A*B<2*a*b

theorem factor (M : DFA α Q) (u z : List α) : arr M (run u z)=next M u z ∘ arr M u := by
  funext q;simp [arr,run,next,DFA.evalFrom_of_append]

theorem capped (M : DFA α Q) (hs : M.IsSynchronizing) (c : ℕ) (Good : List α → Prop)
    (closed : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → Good (run u z))
    (tracked : ∀ u,Good u → c+1<rank M u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 →
      rank M (run u z)<rank M u → histogramOverlap M u z≤c)
    (v : List α) (known : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+(Fintype.card Q-1)≤credit c (rank M v)*(v.length+(Fintype.card Q-1)) := by
  apply KernelSandwich.raw M hs c Good closed _ v known
  intro u gu cap z zl less
  have shape:=tracked u gu cap z zl less
  unfold histogramOverlap at shape;rw [factor] at shape
  exact (KernelSpectrum.bound univ (arr M u) (next M u z)).trans shape

theorem separates (M : DFA α Q) (u z : List α) (less : rank M (run u z)<rank M u) (n : near M u z) :
    (unmerged (image M u) (next M u z)).card=0 := by
  obtain ⟨a,A,b,B,old,new,small⟩:=n
  rw [actual,factor] at new
  unfold rank at less;rw [actual] at less
  exact KernelShape.no_singletons univ (arr M u) (next M u z) a A b B old new small less

theorem physical (M : DFA α Q) (hs : M.IsSynchronizing) (Good : List α → Prop)
    (closed : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → Good (run u z))
    (test : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → near M u z)
    (v : List α) (known : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 3*(w.length+Fintype.card Q+1)+2*(rank M v)^2≤
      3*rank M v*(v.length+Fintype.card Q+1)+2 :=
  KernelHalf.raw M hs Good closed (fun u gu z zl less => separates M u z less (test u gu z zl less)) v known

theorem whole (M : DFA α Q) (hs : M.IsSynchronizing)
    (test : ∀ u z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → near M u z) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 3*w.length+1≤(Fintype.card Q)^2 :=
  KernelHalf.empty M hs (fun u z zl less => separates M u z less (test u z zl less))

#print axioms capped
#print axioms physical
#print axioms whole
end KernelTable
