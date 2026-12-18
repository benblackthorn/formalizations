module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M2At0
import ConductorDescent.Applications.Native1M2At48
import ConductorDescent.Applications.Native1M2At96
import ConductorDescent.Applications.Native1M2At144

/-!
# The first moment (1, 2)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,509,692 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_2 : Bundle [(1, 2)] 320509692 := by
  have h := interval_1_2_144.join (endpoint (by decide) (by decide))
  have h := interval_1_2_96.join h
  have h := interval_1_2_48.join h
  have h := interval_1_2_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
