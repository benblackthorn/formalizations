module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 5

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_5_9_0 : Checked 5 9 0 23 := range (by decide +kernel)

theorem checks_5_9_23 : Checked 5 9 23 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
