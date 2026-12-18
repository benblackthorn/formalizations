module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 2

The larger new upper site ranges from 0 through 27.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_9_0 : Checked 2 9 0 6 := range (by decide +kernel)

theorem checks_2_9_6 : Checked 2 9 6 14 := range (by decide +kernel)

theorem checks_2_9_14 : Checked 2 9 14 16 := range (by decide +kernel)

theorem checks_2_9_16 : Checked 2 9 16 17 := range (by decide +kernel)

theorem checks_2_9_17 : Checked 2 9 17 20 := range (by decide +kernel)

theorem checks_2_9_20 : Checked 2 9 20 25 := range (by decide +kernel)

theorem checks_2_9_25 : Checked 2 9 25 27 := range (by decide +kernel)

theorem checks_2_9_27 : Checked 2 9 27 28 := range (by decide +kernel)

end ConductorDescent.ThinProducts
