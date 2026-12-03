import SaturatedPencil

/-! Read a genuine unit defect and its orientation directly from the
physical return. The two distinguished coordinates have integer occupancies. -/
namespace SaturatedEdge
open Finset Module SaturatedRows
variable {I : Type*} [Fintype I] [DecidableEq I]

def multiplicity (f : I → I) (y : I) := (univ.filter (fun i => f i=y)).card

theorem tally_count (f : I → I) (y : I) : tally f y=(multiplicity f y:ℚ) := by
  classical
  simp [tally,Finsupp.finsetSum_apply,atom,Finsupp.single_apply,multiplicity]

def Direction (f : I → I) (miss dup : I) := miss≠dup ∧ multiplicity f miss=0 ∧ multiplicity f dup=2 ∧
  ∀ x : I,x≠miss → x≠dup → multiplicity f x=1

theorem orient (f : I → I) (i j : I) (ne : i≠j) (t : ℚ) (nz : t≠0)
    (eq : tally f-tally id=t • (atom i-atom j)) :
    Direction f i j ∨ Direction f j i := by
  have ident (y : I) : multiplicity (id : I → I) y=1 := by
    have cnt:=tally_count (id : I → I) y
    rw [read_one] at cnt
    exact_mod_cast cnt.symm
  have atI:=congrArg (fun v : Row I => v i) eq
  have atJ:=congrArg (fun v : Row I => v j) eq
  simp [Finsupp.sub_apply,Finsupp.smul_apply,tally_count,ident,atom,ne,ne.symm] at atI atJ
  have total : multiplicity f i+multiplicity f j=2 := by exact_mod_cast (show (multiplicity f i:ℚ)+(multiplicity f j:ℚ)=2 by linarith)
  have off : multiplicity f i≠1 := by intro one;rw [one] at atI;norm_num at atI;exact nz (by linarith)
  have rest (x : I) (xi : x≠i) (xj : x≠j) : multiplicity f x=1 := by
    have read:=congrArg (fun v : Row I => v x) eq
    simp [Finsupp.sub_apply,Finsupp.smul_apply,tally_count,ident,atom,xi,xj] at read
    exact_mod_cast (show (multiplicity f x:ℚ)=1 by linarith)
  by_cases m : multiplicity f i=0
  · exact Or.inl ⟨ne,m,by omega,rest⟩
  · exact Or.inr ⟨ne.symm,by omega,by omega,fun x xj xi => rest x xi xj⟩

theorem gain (f : I → I) (miss dup : I) (edge : Direction f miss dup) (S : Finset I) (inside : dup∈S)
    (outside : miss∉S) : (univ.filter (fun i => f i∈S)).card=S.card+1 := by
  classical
  obtain ⟨_,_,two,other⟩:=edge
  have separate : S.erase dup ∪ {dup}=S := by simp [inside]
  have sum : (univ.filter (fun i => f i∈S)).card=∑ y∈S,multiplicity f y :=
    (sum_card_fiberwise_eq_card_filter _ _ _).symm
  rw [sum,←sum_erase_add _ _ inside,two]
  have each : ∑ y∈S.erase dup,multiplicity f y=(S.erase dup).card := by
    calc ∑ y∈S.erase dup,multiplicity f y = ∑ _y∈S.erase dup,1 := by
           apply sum_congr rfl;intro y hy
           obtain ⟨yd,ys⟩:=mem_erase.mp hy
           exact other y (fun eq => outside (eq ▸ ys)) yd
         _ = _ := by simp
  rw [each];have sz:=card_erase_add_one inside;omega

#print axioms orient
#print axioms gain
end SaturatedEdge
