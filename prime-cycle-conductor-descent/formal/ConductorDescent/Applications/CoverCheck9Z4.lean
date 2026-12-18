module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 4

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_4_9_0 : Checked 4 9 0 18 := range (by decide +kernel)

theorem checks_4_9_18 : Checked 4 9 18 28 := range (by decide +kernel)

theorem checks_4_9_28 : Checked 4 9 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
