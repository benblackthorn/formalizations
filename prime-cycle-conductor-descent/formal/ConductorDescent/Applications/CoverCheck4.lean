module

public import ConductorDescent.Applications.CoverRange

/-!
# Lower masks of size 4

Test all five normal forms of the shared triple.
-/

public section

namespace ConductorDescent.ThinProducts

theorem checks_2_4_0 : Checked 2 4 0 29 := range (by decide +kernel)

theorem checks_3_4_0 : Checked 3 4 0 29 := range (by decide +kernel)

theorem checks_4_4_0 : Checked 4 4 0 29 := range (by decide +kernel)

theorem checks_5_4_0 : Checked 5 4 0 29 := range (by decide +kernel)

theorem checks_9_4_0 : Checked 9 4 0 29 := range (by decide +kernel)

end ConductorDescent.ThinProducts
