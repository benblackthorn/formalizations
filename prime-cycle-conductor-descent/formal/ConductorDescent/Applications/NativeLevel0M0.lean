module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native0M0At0
import ConductorDescent.Applications.Native0M0At45
import ConductorDescent.Applications.Native0M0At93
import ConductorDescent.Applications.Native0M0At141

/-!
# The first moment (0, 0)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 9,021,744 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_0_0 : Bundle [(0, 0)] 9021744 := by
  have h := interval_0_0_141.join (endpoint (by decide) (by decide))
  have h := interval_0_0_93.join h
  have h := interval_0_0_45.join h
  have h := interval_0_0_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
