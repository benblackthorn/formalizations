module

public import RFT31PrintedFourTargetOrbitStatement
import RFT31PrintedFourTargetProof

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

/-- Bind the public actual-orbit proposition to the original stronger proof. -/
theorem four_target_orbit_conforms : FourTargetOrbitClauses := by
  unfold FourTargetOrbitClauses
  exact four_target_on_actual_orbits

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
