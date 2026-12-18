module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M10At0
import ConductorDescent.Applications.Native1M10At48
import ConductorDescent.Applications.Native1M10At96
import ConductorDescent.Applications.Native1M10At144

/-!
# The first moment (1, 10)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,509,692 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_10 : Bundle [(1, 10)] 320509692 := by
  have h := interval_1_10_144.join (endpoint (by decide) (by decide))
  have h := interval_1_10_96.join h
  have h := interval_1_10_48.join h
  have h := interval_1_10_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
