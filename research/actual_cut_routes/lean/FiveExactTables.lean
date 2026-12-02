import FiveExactPiece0
import FiveExactPiece1
import FiveExactPiece2
import FiveExactPiece3
import FiveExactPiece4
import FiveExactPiece5
import FiveExactPiece6
import FiveExactPiece7

/-! Coverage of all sixty minimal transitive five-point menus. -/
namespace FiveExactTables
open WeightedFiveCheck FiveProgramTableTools
theorem all (g : List (List Nat)) (hg : g∈listed) : Tables g := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact table0
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table15
  · exact table16
  · exact table17
  · exact table18
  · exact table19
  · exact table20
  · exact table21
  · exact table22
  · exact table23
  · exact table24
  · exact table25
  · exact table26
  · exact table27
  · exact table28
  · exact table29
  · exact table30
  · exact table31
  · exact table32
  · exact table33
  · exact table34
  · exact table35
  · exact table36
  · exact table37
  · exact table38
  · exact table39
  · exact table40
  · exact table41
  · exact table42
  · exact table43
  · exact table44
  · exact table45
  · exact table46
  · exact table47
  · exact table48
  · exact table49
  · exact table50
  · exact table51
  · exact table52
  · exact table53
  · exact table54
  · exact table55
  · exact table56
  · exact table57
  · exact table58
  · exact table59
#print axioms all
end FiveExactTables
