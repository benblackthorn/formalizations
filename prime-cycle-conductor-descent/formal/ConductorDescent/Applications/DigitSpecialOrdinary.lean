module

public import ConductorDescent.Applications.DigitBoth

/-!
# Ordinary twelve-dimensional systems on the exceptional masks

Some codes on masks 175, 325 and 326 use the same six by six
split as all the ordinary masks.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1401 : Solved 1401 6 := ordinary (by decide) (by decide +kernel)

theorem fixed_325_outer : Both 325 0 := both_of_verified (by decide) (by decide +kernel)

theorem solved_2611 : Solved 2611 2 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
