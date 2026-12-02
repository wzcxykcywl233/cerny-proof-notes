import FivePriceFamily
import FiveExactTables

/-! The five-point physical reset bound with three prices. -/
namespace FiveExactPrice
abbrev reset := @FivePriceFamily.reset FiveExactTables.all
#print axioms reset
end FiveExactPrice
