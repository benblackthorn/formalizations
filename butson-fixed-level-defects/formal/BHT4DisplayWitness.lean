module

public import BHT4DisplayStatement
import BHT4DisplaySolution

noncomputable section

namespace BHT4Printed.Witness

public theorem height_two :
    Fintype.card (Word 2) = 100 ∧ levelFive 2 := by
  have native := (BHT4Printed.all_marks first).2.2.2.2 2 (by decide)
  have printed : statementAt first := BHT4Printed.solution
  have at_two := printed.2.2.2.2 2 (by decide)
  exact ⟨native.1.trans (by decide), at_two.2⟩

end BHT4Printed.Witness
