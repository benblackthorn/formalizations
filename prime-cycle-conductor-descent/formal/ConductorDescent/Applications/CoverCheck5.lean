module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 5

Test all five normal forms of the shared triple.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_5_0 : Checked 2 5 0 29 := range (by decide +kernel)

theorem checks_3_5_0 : Checked 3 5 0 29 := range (by decide +kernel)

theorem checks_4_5_0 : Checked 4 5 0 29 := range (by decide +kernel)

theorem checks_5_5_0 : Checked 5 5 0 29 := range (by decide +kernel)

theorem checks_9_5_0 : Checked 9 5 0 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
