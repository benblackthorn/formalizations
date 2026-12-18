module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 9

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_9_10_0 : Checked 9 10 0 17 := range (by decide +kernel)

theorem checks_9_10_17 : Checked 9 10 17 20 := range (by decide +kernel)

theorem checks_9_10_20 : Checked 9 10 20 21 := range (by decide +kernel)

theorem checks_9_10_21 : Checked 9 10 21 24 := range (by decide +kernel)

theorem checks_9_10_24 : Checked 9 10 24 28 := range (by decide +kernel)

theorem checks_9_10_28 : Checked 9 10 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
