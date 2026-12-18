module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 5

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_5_10_0 : Checked 5 10 0 15 := range (by decide +kernel)

theorem checks_5_10_15 : Checked 5 10 15 22 := range (by decide +kernel)

theorem checks_5_10_22 : Checked 5 10 22 25 := range (by decide +kernel)

theorem checks_5_10_25 : Checked 5 10 25 28 := range (by decide +kernel)

theorem checks_5_10_28 : Checked 5 10 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
