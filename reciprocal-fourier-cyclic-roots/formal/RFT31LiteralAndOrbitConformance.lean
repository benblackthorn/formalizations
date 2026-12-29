module

public import RFT31LiteralAndOrbitStatement
import RFT31OriginalLiteralRosterFiniteness
import RFT31PrintedFourTargetOrbitConformance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open RFT31.OriginalTernaryPremises.LiteralRoster (original_roster_shores_finite)

/-- Bind the exact literal-bank theorem and the existing actual-orbit theorem. -/
theorem literal_and_orbit_conforms : LiteralAndOrbitClauses :=
  ⟨original_roster_shores_finite, four_target_orbit_conforms⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
