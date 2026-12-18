module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M13At0
import ConductorDescent.Applications.Native1M13At44
import ConductorDescent.Applications.Native1M13At92
import ConductorDescent.Applications.Native1M13At140

/-!
# The first moment (1, 13)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,508,432 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_13 : Bundle [(1, 13)] 320508432 := by
  have h := interval_1_13_140.join (endpoint (by decide) (by decide))
  have h := interval_1_13_92.join h
  have h := interval_1_13_44.join h
  have h := interval_1_13_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
