module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 10 with third site 2

The larger new upper site ranges from 28 through 28.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_10_28 : Checked 2 10 28 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
