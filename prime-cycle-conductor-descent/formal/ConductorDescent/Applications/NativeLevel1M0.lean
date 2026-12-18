module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M0At0
import ConductorDescent.Applications.Native1M0At48
import ConductorDescent.Applications.Native1M0At96
import ConductorDescent.Applications.Native1M0At144

/-!
# The first moment (1, 0)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 322,496,712 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_0 : Bundle [(1, 0)] 322496712 := by
  have h := interval_1_0_144.join (endpoint (by decide) (by decide))
  have h := interval_1_0_96.join h
  have h := interval_1_0_48.join h
  have h := interval_1_0_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
