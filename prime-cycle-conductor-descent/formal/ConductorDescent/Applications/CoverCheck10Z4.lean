module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 4

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_4_10_0 : Checked 4 10 0 9 := range (by decide +kernel)

theorem checks_4_10_9 : Checked 4 10 9 20 := range (by decide +kernel)

theorem checks_4_10_20 : Checked 4 10 20 26 := range (by decide +kernel)

theorem checks_4_10_26 : Checked 4 10 26 28 := range (by decide +kernel)

theorem checks_4_10_28 : Checked 4 10 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
