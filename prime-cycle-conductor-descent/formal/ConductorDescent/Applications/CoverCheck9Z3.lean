module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 3

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_3_9_0 : Checked 3 9 0 13 := range (by decide +kernel)

theorem checks_3_9_13 : Checked 3 9 13 27 := range (by decide +kernel)

theorem checks_3_9_27 : Checked 3 9 27 28 := range (by decide +kernel)

theorem checks_3_9_28 : Checked 3 9 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
