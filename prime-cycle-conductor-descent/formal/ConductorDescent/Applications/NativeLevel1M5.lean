module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M5At0
import ConductorDescent.Applications.Native1M5At48
import ConductorDescent.Applications.Native1M5At96
import ConductorDescent.Applications.Native1M5At144

/-!
# The first moment (1, 5)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,504,040 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_5 : Bundle [(1, 5)] 320504040 := by
  have h := interval_1_5_144.join (endpoint (by decide) (by decide))
  have h := interval_1_5_96.join h
  have h := interval_1_5_48.join h
  have h := interval_1_5_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
