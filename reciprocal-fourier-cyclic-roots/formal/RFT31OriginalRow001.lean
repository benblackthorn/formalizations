module

public import RFT31OriginalTernaryPremises
public import RFT31OriginalLiteralData001_040

public section

namespace RFT31.OriginalTernaryPremises.Row001

/-- The only nonzero lag of this exact row passes the coefficient test. -/
theorem checks : Checks row := by
  intro h h0
  change ZMod 2 at h
  fin_cases h
  all_goals
    first
    | exact False.elim (h0 rfl)
    | decide

end RFT31.OriginalTernaryPremises.Row001
