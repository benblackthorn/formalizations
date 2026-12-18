module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 2

The larger new upper site ranges from 0 through 16.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_10_0 : Checked 2 10 0 5 := range (by decide +kernel)

theorem checks_2_10_5 : Checked 2 10 5 7 := range (by decide +kernel)

theorem checks_2_10_7 : Checked 2 10 7 11 := range (by decide +kernel)

theorem checks_2_10_11 : Checked 2 10 11 14 := range (by decide +kernel)

theorem checks_2_10_14 : Checked 2 10 14 16 := range (by decide +kernel)

theorem checks_2_10_16 : Checked 2 10 16 17 := range (by decide +kernel)

end ConductorDescent.ThinProducts
