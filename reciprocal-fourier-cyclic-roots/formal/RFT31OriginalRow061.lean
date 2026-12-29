module

public import RFT31OriginalTernaryPremises
public import RFT31OriginalLiteralData041_080

public section

open RFT31.OriginalTernaryPremises.Row056 renaming shoreB → shoreA

namespace RFT31.OriginalTernaryPremises.Row061

/-- The coefficient check on each original nonzero lag. -/
theorem checks : Checks row := by
  intro h h0
  change ZMod 26 at h
  fin_cases h
  all_goals
    first
    | exact False.elim (h0 rfl)
    | decide

end RFT31.OriginalTernaryPremises.Row061
