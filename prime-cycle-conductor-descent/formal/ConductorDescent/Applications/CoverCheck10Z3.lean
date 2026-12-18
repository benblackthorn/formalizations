module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 3

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_3_10_0 : Checked 3 10 0 6 := range (by decide +kernel)

theorem checks_3_10_6 : Checked 3 10 6 16 := range (by decide +kernel)

theorem checks_3_10_16 : Checked 3 10 16 24 := range (by decide +kernel)

theorem checks_3_10_24 : Checked 3 10 24 27 := range (by decide +kernel)

theorem checks_3_10_27 : Checked 3 10 27 28 := range (by decide +kernel)

theorem checks_3_10_28 : Checked 3 10 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
