module

public import RFT31OriginalTernaryPremises
public import RFT31OriginalLiteralData121_155

public section

namespace RFT31.OriginalTernaryPremises.Row149

/-- The coefficient check on each original nonzero lag. -/
theorem checks : Checks row := by
  intro h h0
  change ZMod 44 at h
  fin_cases h
  all_goals
    first
    | exact False.elim (h0 rfl)
    | decide +kernel

end RFT31.OriginalTernaryPremises.Row149
