module

public import ConductorDescent.Applications.NativeEndpoint
import ConductorDescent.Applications.Native1M1At0
import ConductorDescent.Applications.Native1M1At44
import ConductorDescent.Applications.Native1M1At91
import ConductorDescent.Applications.Native1M1At139

/-!
# The first moment (1, 1)

Combine the successive intervals through quadratic address 180.
The multiplier choices give a total contribution of 320,644,512 words.
-/

public section

namespace ConductorDescent.Nineteen.Columns

theorem level_1_1 : Bundle [(1, 1)] 320644512 := by
  have h := interval_1_1_139.join (endpoint (by decide) (by decide))
  have h := interval_1_1_91.join h
  have h := interval_1_1_44.join h
  have h := interval_1_1_0.join h
  exact h.single (by unfold Level Slope; decide)

end ConductorDescent.Nineteen.Columns
