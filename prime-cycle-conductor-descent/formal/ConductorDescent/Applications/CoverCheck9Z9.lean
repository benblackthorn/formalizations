module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 9

The larger new upper site ranges from 0 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_9_9_0 : Checked 9 9 0 20 := range (by decide +kernel)

theorem checks_9_9_20 : Checked 9 9 20 27 := range (by decide +kernel)

theorem checks_9_9_27 : Checked 9 9 27 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
