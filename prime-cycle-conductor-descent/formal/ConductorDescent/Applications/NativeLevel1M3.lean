module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M3At0
import ConductorDescent.Applications.Native1M3At49
import ConductorDescent.Applications.Native1M3At97
import ConductorDescent.Applications.Native1M3At145

/-!
# The first moment (1, 3)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,508,432 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_3 : Bundle [(1, 3)] 320508432 := by
  have h := interval_1_3_145.join (endpoint (by decide) (by decide))
  have h := interval_1_3_97.join h
  have h := interval_1_3_49.join h
  have h := interval_1_3_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
