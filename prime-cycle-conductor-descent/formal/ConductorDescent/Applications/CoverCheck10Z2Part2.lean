module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 2

The larger new upper site ranges from 17 through 27.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_10_17 : Checked 2 10 17 18 := range (by decide +kernel)

theorem checks_2_10_18 : Checked 2 10 18 20 := range (by decide +kernel)

theorem checks_2_10_20 : Checked 2 10 20 22 := range (by decide +kernel)

theorem checks_2_10_22 : Checked 2 10 22 24 := range (by decide +kernel)

theorem checks_2_10_24 : Checked 2 10 24 26 := range (by decide +kernel)

theorem checks_2_10_26 : Checked 2 10 26 27 := range (by decide +kernel)

theorem checks_2_10_27 : Checked 2 10 27 28 := range (by decide +kernel)

end ConductorDescent.ThinProducts
