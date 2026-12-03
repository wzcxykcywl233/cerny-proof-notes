import AnchorMargin
/-! An unbounded family with no anchor mark. Every affordable return
is singular. Positive-target screening succeeds while the full-support
cut condition fails. -/
namespace AnchorMissingMark
open Finset AnchorPackets AnchorMargin
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Marks (o : I) := {j : I // j≠o}
def n (o : I) (_ : Unit) (x : I) : ℕ := if x=o then 2 else 1
def f (o : I) (_ : Unit) (j : Marks o) (x : I) := if x=j.val then o else x
def p (o : I) (_ : Unit) (j : Marks o) := j.val
def mix (_ : Unit) : ℚ:=1
def wt (o : I) (_ : Unit) (_ : Marks o) : ℚ:=1

theorem all (o : I) : support (n o ())=univ:=by
  apply eq_univ_of_forall;intro x;apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_cases h : x=o <;> simp [n,h]

theorem score (o : I) (T : Finset I) : value (drift (n o) mix) T=(if o∈T then 1 else 0 : ℚ):=by
  have each (x : I) : drift (n o) mix x=if x=o then 1 else 0:=by
    by_cases h : x=o <;> norm_num [drift,mix,n,h]
  simp [value,each]

theorem data (o : I) (k : Unit) (j : Marks o) : marked (f o k j) (p o k j) (n o k):=by
  have ne:=j.property
  intro x
  by_cases xo : x=o
  · subst x
    have eq : (univ.filter (fun i => f o k j i=o))=insert j.val {o}:=by
      ext i;by_cases h : i=j.val <;> simp [f,h]
    rw [eq,card_insert_of_notMem (by simpa using ne),card_singleton]
    simp [n,p,ne]
  by_cases xj : x=j.val
  · subst x
    have eq : (univ.filter (fun i => f o k j i=j.val))=∅:=by
      ext i;by_cases h : i=j.val <;> simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false] <;> simp [f,h,Ne.symm ne]
    simp [eq,p,n,ne]
  · have eq : (univ.filter (fun i => f o k j i=x))={x}:=by
      ext i;by_cases h : i=j.val <;> simp only [mem_filter,mem_univ,true_and,mem_singleton] <;> simp [f,h,Ne.symm xo,Ne.symm xj]
    simp [eq,n,p,xo,Ne.symm xj]

theorem accepted (o : I) : AnchorMargin.localCuts (n o) mix (f o) (p o) (wt o):=by
  intro k B q non _sub proper feasible _room _more
  cases k
  rw [all] at feasible proper
  obtain ⟨O,os,_oq,positive⟩:=feasible
  have empty : O=∅:=by simpa using os
  have anchor : o∈B:=by by_contra h;simp [score,empty,h] at positive
  obtain ⟨j,_,outside⟩:=not_subset.mp (show ¬univ⊆B from fun h => proper (eq_univ_of_forall fun x => h (mem_univ x)))
  let z : Marks o:=⟨j,fun h => outside (h ▸ anchor)⟩
  have fixed (a : Marks o) : o∈pull (f o () a) B:=by apply mem_filter.mpr;exact ⟨mem_univ _,by simp [f,Ne.symm a.property,anchor]⟩
  left
  apply sum_pos'
  · intro a _;simp [score,fixed a,wt]
  · exact ⟨z,mem_filter.mpr ⟨mem_univ _,outside⟩,by simp [score,fixed z,wt]⟩

theorem rejected (o b : I) (ne : b≠o) : ¬AnchorPacketRaw.positiveCuts (n o) mix (f o) (p o) (wt o):=by
  intro cuts
  let B:=univ.erase o
  have non : B.Nonempty:=⟨b,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have proper : B≠support (n o ()):=by
    rw [all];intro h;exact notMem_erase o univ (show o∈B by rw [h];exact mem_univ _)
  have hs:=cuts () B non (by rw [all];exact subset_univ _) proper
  have empty : univ.filter (fun a : Marks o => p o () a∉B)=∅:=by
    ext a;simp [p,B,a.property]
  rw [empty,sum_empty] at hs;exact (lt_irrefl _ hs)

#print axioms data
#print axioms accepted
#print axioms rejected
end AnchorMissingMark
