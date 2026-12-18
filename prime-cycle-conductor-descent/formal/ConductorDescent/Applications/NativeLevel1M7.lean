module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M7At0
import ConductorDescent.Applications.Native1M7At49
import ConductorDescent.Applications.Native1M7At97
import ConductorDescent.Applications.Native1M7At140

/-!
# The first moment (1, 7)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,502,852 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_7 : Bundle [(1, 7)] 320502852 := by
  have h := interval_1_7_140.join (endpoint (by decide) (by decide))
  have h := interval_1_7_97.join h
  have h := interval_1_7_49.join h
  have h := interval_1_7_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
