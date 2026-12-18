module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M11At0
import ConductorDescent.Applications.Native1M11At49
import ConductorDescent.Applications.Native1M11At97
import ConductorDescent.Applications.Native1M11At145

/-!
# The first moment (1, 11)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,502,852 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_11 : Bundle [(1, 11)] 320502852 := by
  have h := interval_1_11_145.join (endpoint (by decide) (by decide))
  have h := interval_1_11_97.join h
  have h := interval_1_11_49.join h
  have h := interval_1_11_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
