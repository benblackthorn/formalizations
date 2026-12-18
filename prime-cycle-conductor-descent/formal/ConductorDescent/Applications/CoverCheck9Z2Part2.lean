module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 9 with third site 2

The larger new upper site ranges from 28 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_9_28 : Checked 2 9 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
