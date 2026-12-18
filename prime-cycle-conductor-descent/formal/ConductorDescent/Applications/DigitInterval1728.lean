module

public import ConductorDescent.Applications.DigitSolved

/-!
# Digit systems 1728 through 1759

The rows between these indices need no exceptional case.
-/

public section

namespace ConductorDescent.DigitCheck

theorem solved_1728 : Solved 1728 32 := ordinary (by decide) (by decide +kernel)

end ConductorDescent.DigitCheck
