module

public import RFT31OriginalTernaryPremises
public import RFT31OriginalLiteralData001_040

public section

namespace RFT31.OriginalTernaryPremises.Row002

/-- Four closed coefficient checks, one for each physical nonzero lag. -/
theorem checks : Checks row := by
  intro h h0
  change ZMod 5 at h
  fin_cases h
  all_goals
    first
    | exact False.elim (h0 rfl)
    | decide

end RFT31.OriginalTernaryPremises.Row002
